import RouterProofs.Top.BridgePollLoopsBase

/-! # Amortized per-port loop bounds and contracts for `Router::poll` and `Device::send`

Provides `table_way_work`, `PlacesPollWorkContract`, `PollSendStateContract`
(parameterized over any reachable invariant `Inv` implying `RouterBaseInv`),
and the amortized step bounds for `run_timers` (single shared `Link::pull`
potential across all `≤ 56` notices with tightened `Used::may_ask`) and
`send_waiting_loop` used by `Top/BridgePollBounds`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Places (placesMem)

open RouterProofs.Effect.Interface (PlacesLink PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `Table::way` and concrete leaf step bounds -/

/-- Discharges `hWay` in `BridgeSimpleBounds` from `Work.table_way_bounded`. -/
theorem table_way_work {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    {routeRoom : room.Room Routes RouteBy}
    {routesIn : Routes → List RouteBy}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (to_ : fictionet_core.addresses.Address) :
    Bounded (Counted.table.Table.way portRoom routeRoom t from_ is_made to_)
      (wayBound (portsIn t.ports).length (routesIn t.routes).length) :=
  Work.table_way_bounded hPorts hRoutes t from_ is_made to_
    Work.Kinds.is_unicast_work
    (fun s hs f a => by rw [← hs]; exact Work.Interface.owns_work s f a)
    (fun s p => Work.Interface.broadcasts_work s p to_)
    (fun s p => Work.Interface.network_of_work s p to_)

theorem header_read_work_le (bytes : Slice U8) :
    Bounded (Counted.header.read bytes) 8192 :=
  (Work.Header.read_work bytes).mono (by cost_norm; omega)

/-- Tight step bound for `Used::may_ask` (IPv4 only runs `select_source4`;
IPv6 only scans the 8-slot `Nd::own` array). -/
private theorem used_may_ask_tight_work {D : Type _} (self : interface.Used D)
    (hop : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.Used.may_ask self hop) 63 := by
  have hv4c : 1 + Work.Interface.givenAddrsSplitCost +
      (1 + 8 * (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost +
        fictionet_layer_ip.Counted.mask4.cost) +
        fictionet_core.Counted.addresses.Address.v4.cost) ≤ 62 := by
    unfold Work.Interface.givenAddrsSplitCost; cost_norm; omega
  have hv6c : 1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8) ≤ 62 := by
    cost_norm; omega
  unfold Counted.interface.Used.may_ask
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases hop with
  | V4 a =>
    have hsf : Bounded (Counted.interface.Used.source_for self (.V4 a)) 62 := by
      unfold Counted.interface.Used.source_for
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (Work.Interface.given_addrs_split_work self.own)
        (fun sp _ _ => ?_) (by omega)
      rcases sp with ⟨v4, n4, _, _⟩
      refine Bounded.bind_lift fun s hs => ?_
      have hslen : s.length = 8 := by
        simp only [Std.lift, ok.injEq] at hs; subst hs
        simp [Slice.length, Array.val_to_slice, v4.property]
      refine Bounded.bind_lift fun dst _ => ?_
      refine Bounded.bind_sub (Work.Interface.select_source4_work s n4 dst)
        (fun o _ _ => ?_) (by rw [hslen]; omega)
      cases o with
      | none => exact Bounded.pure_le _ _
      | some own =>
        exact (Bounded.bind (fictionet_core.Counted.addresses.Address.v4.bounded own)
          fun _ => Bounded.pure _).mono (by rw [hslen]; omega)
    exact Bounded.bind_sub hsf (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  | V6 _ =>
    exact Bounded.bind_sub
      ((Work.Interface.nd_assigned_source_places_work self.link.nd).mono hv6c)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)

/-- Tight step bound for `Used::no_source6` (two 8-slot `Nd::own` scans). -/
private theorem used_no_source6_tight_work {D : Type _} (self : interface.Used D) :
    Bounded (Counted.interface.Used.no_source6 self) 63 := by
  have hcost : 1 + (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) +
      (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) ≤ 63 := by
    cost_norm; omega
  exact (Work.Interface.used_no_source6_work self).mono hcost

private theorem endWaitsExtraCost_le : Counted.endWaitsExtraCost ≤ 16 := by
  unfold Counted.endWaitsExtraCost; cost_norm; omega

/-! ## 2. Leaf work contracts for `RouterLink` link operations and poll/send amortization -/

section PollLoops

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

/-- Reachable-port amortized work bounds for router-`RouterLink` link operations used by
`run_timers` (`pullPot` telescopes across every `Used::unanswered` call on a port)
and `serve` (`send_own_loop`), guarded by `PlacesLinkInv` and `ExtraSettleInv`. -/
structure PlacesPollWorkContract (K_pull_total K_pull_exit K_own : Nat) : Type where
  pullPot : U64 → PlacesLink → Nat
  pullPot_le : ∀ ms l, PlacesLinkInv l → ExtraSettleInv l → pullPot ms l ≤ K_pull_total
  unanswered_amortized : ∀ (u : interface.Used (Recorded D)) (ms : U64) o u' c,
    PlacesLinkInv u.link → ExtraSettleInv u.link →
    (Counted.interface.Used.unanswered u ms).run = ok ((o, u'), c) →
    c + pullPot ms u'.link ≤ pullPot ms u.link + (if o.isSome then 0 else K_pull_exit)
  send_own_loop_work : ∀ (portMutBack : Option (interface.Used (Recorded D)) → table.Table Ports Routes)
      (ms : U64) (now : Instant) (u : interface.Used (Recorded D)),
    PlacesLinkInv u.link → ExtraSettleInv u.link →
    Bounded (Counted.router.Router.send_own_loop (recording driver) portMutBack ms now u) K_own

/-- Per-packet amortized budget of `Router::take`. -/
def takeAmortizedCap (P R S mtu L : Nat) : Nat :=
  880 * S + 4096 * P + 126 * R + 124 * mtu + 128 * L + 77750

/-- Per-failed-slot budget of `Router::fail`. -/
def failCap (P R S mtu : Nat) : Nat :=
  64 * S + 3400 * P + 84 * R + 4 * mtu + 70000

/-- Reachable-state work invariants and amortization measures across `Device::send`
and `Router::poll`, parameterized over any reachable invariant `Inv` implying
`RouterBaseInv` and per-slot constant potential ceiling `K_pot_c`. -/
structure PollSendStateContract (Inv : router.Router Ports Routes Slots R → Prop)
    (K_pot_c : Nat) (n : Sizes) : Type where
  free_read_advance_inv : ∀ s now s1 s2 c1 c2,
    Inv s → RouterSizedInv portsIn routesIn n s →
    (Counted.router.Router.free_read portRoom routeRoom slotRoom rule (recording driver)
      { s with is_lent := false }).run = ok (s1, c1) →
    (Counted.router.Router.advance portRoom routeRoom slotRoom rule (recording driver)
      s1 now).run = ok (s2, c2) →
    Inv s2 ∧ s2.is_lent = false ∧ RouterSizedInv portsIn routesIn n s2
  send_prep_inv : ∀ s slot back oct seen pr c1 c2 c3 c4,
    Inv s → s.is_lent = true → RouterSizedInv portsIn routesIn n s →
    (Counted.queue.Queue.at_hand_mut slotRoom s.queue).run = ok ((slot, back), c1) →
    (Counted.memory.Slot.impl.octets slot).run = ok (oct, c2) →
    (Counted.header.read oct).run = ok (some seen, c3) →
    (Counted.memory.Slot.room slot (Slice.len seen.octets)).run = ok (pr, c4) →
    Inv { s with queue := back (pr.2 pr.1), is_lent := false } ∧
    ∀ sl, queue.Queue.impl.at_hand slotRoom (back (pr.2 pr.1)) = ok sl →
      sl.len.val ≤ MTU.val ∧ sl.len.val ≤ 65575
  pass_false_bound : ∀ (s : router.Router Ports Routes Slots R),
    Inv s → s.is_lent = false →
    (∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl →
      sl.len.val ≤ MTU.val ∧ sl.len.val ≤ 65575) →
    RouterSizedInv portsIn routesIn n s →
    Bounded (Counted.router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s false)
      (128 * (slotsIn slots).length + 4096 * n.ports + 126 * n.routes + 60 * MTU.val + 115000)
  notices : Usize → router.Router Ports Routes Slots R → Nat
  asked : router.Router Ports Routes Slots R → Nat
  notices_le : ∀ s port, Inv s → notices port s ≤ 56
  asked_le : ∀ s, Inv s → asked s ≤ (slotsIn slots).length
  unanswered_step : ∀ port ms s o s1 c,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    ms.val ≤ s.table.now.micros.val.toNat / 1000 →
    (Counted.router.Router.unanswered portRoom routeRoom slotRoom rule (recording driver) s port ms).run =
      ok ((o, s1), c) →
    Inv s1 ∧ s1.is_lent = false ∧ RouterSizedInv portsIn routesIn n s1 ∧
    s1.table.now = s.table.now ∧
    asked s1 ≤ asked s ∧ (o.isSome → notices port s1 < notices port s)
  run_timers_port_mut_step : ∀ s port t,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    (∃ o back, table.Table.port_mut portRoom routeRoom s.table port = ok (o, back) ∧
      ((o = none ∧ t = back none) ∨ ∃ used, o = some used ∧
        (t = back (some { used with wake := 0#u64, is_blocked := false }) ∨ t = back (some used)))) →
    Inv { s with table := t } ∧
    RouterSizedInv portsIn routesIn n { s with table := t } ∧
    t.now = s.table.now ∧
    notices port { s with table := t } ≤ notices port s ∧
    asked { s with table := t } ≤ asked s
  fail_step : ∀ s place wa sl next1 s' c,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    ValidPlace slotsIn s place →
    (slotsIn s.queue.slots)[place.at.val]? = some sl →
    sl.held.is_asked = true →
    (Counted.router.Router.fail portRoom routeRoom slotRoom rule (recording driver) s place wa).run =
      ok ((next1, s'), c) →
    Inv s' ∧ s'.is_lent = false ∧ RouterSizedInv portsIn routesIn n s' ∧
    (∀ p, next1 = some p → ValidPlace slotsIn s' p) ∧
    c ≤ failCap n.ports n.routes (slotsIn slots).length MTU.val ∧
    asked s' + 1 ≤ asked s
  end_waits_notices_le : ∀ port s lost reason s' c,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    (Counted.router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver) s port lost reason).run =
      ok (s', c) →
    notices port s' ≤ notices port s
  end_waits_port_link_eq : ∀ port s lost reason s' c,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    (Counted.router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver) s port lost reason).run =
      ok (s', c) →
    s'.table.now = s.table.now ∧
    (((portsIn s'.table.ports)[port.val]?).bind (·.used)).map (·.link) =
      (((portsIn s.table.ports)[port.val]?).bind (·.used)).map (·.link)
  pot : router.Router Ports Routes Slots R → Nat
  pot_le : ∀ s, Inv s →
    pot s ≤ (slotsIn slots).length * (96 * MTU.val + K_pot_c)
  send_waiting_port_mut_step : ∀ s port t,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    (∃ o back, table.Table.port_mut portRoom routeRoom s.table port = ok (o, back) ∧
      ((o = none ∧ t = back none) ∨ ∃ used, o = some used ∧
        t = back (some { used with wake := core.num.U64.MAX, is_blocked := false }))) →
    Inv { s with table := t } ∧
    RouterSizedInv portsIn routesIn n { s with table := t } ∧
    pot { s with table := t } ≤ pot s
  send_from_waits_blocked_step : ∀ s place sl allowFresh res s1 c,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    ValidPlace slotsIn s place →
    (slotsIn s.queue.slots)[place.at.val]? = some sl →
    (sl.held.is_asked = true ∨ allowFresh = true) →
    (res = router.Sent.Waits ∨ res = router.Sent.Ask ∨ res = router.Sent.Blocked) →
    (Counted.router.Router.send_from portRoom routeRoom slotRoom rule (recording driver)
      s place.at sl.held allowFresh).run = ok ((res, s1), c) →
    Inv s1 ∧ s1.is_lent = false ∧ RouterSizedInv portsIn routesIn n s1 ∧
    ValidPlace slotsIn s1 place ∧
    pot s1 ≤ pot s ∧ c + pot s1 ≤ pot s + 186
  send_from_ended_step : ∀ s place sl allowFresh e s1 next1 s2 c1 c2,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    ValidPlace slotsIn s place →
    (slotsIn s.queue.slots)[place.at.val]? = some sl →
    (sl.held.is_asked = true ∨ allowFresh = true) →
    (Counted.router.Router.send_from portRoom routeRoom slotRoom rule (recording driver)
      s place.at sl.held allowFresh).run = ok ((.Ended e, s1), c1) →
    (Counted.router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver)
      s1 place e).run = ok ((next1, s2), c2) →
    Inv s2 ∧ s2.is_lent = false ∧ RouterSizedInv portsIn routesIn n s2 ∧
    (∀ p, next1 = some p → ValidPlace slotsIn s2 p) ∧
    pot s2 ≤ pot s ∧ c1 + c2 + pot s2 ≤ pot s + 186
  serve_unblocked_step : ∀ s port t,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    (∃ used back l, table.Table.port_mut portRoom routeRoom s.table port = ok (some used, back) ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked
        placesMem used.link = ok l ∧
      t = back (some { used with link := l })) →
    Inv { s with table := t } ∧
    RouterSizedInv portsIn routesIn n { s with table := t } ∧
    pot { s with table := t } ≤ pot s
  send_own_step : ∀ s port s' c,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    (Counted.router.Router.send_own portRoom routeRoom slotRoom rule (recording driver) s port).run =
      ok (s', c) →
    Inv s' ∧ s'.is_lent = false ∧ RouterSizedInv portsIn routesIn n s' ∧
    pot s' ≤ pot s
  take_all_port_mut_step : ∀ s port t,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    (∃ o back, table.Table.port_mut portRoom routeRoom s.table port = ok (o, back) ∧
      ((o = none ∧ t = back none) ∨ ∃ used hm, o = some used ∧
        t = back (some { used with has_more := hm }))) →
    Inv { s with table := t } ∧
    RouterSizedInv portsIn routesIn n { s with table := t } ∧
    pot { s with table := t } ≤ pot s
  take_step : ∀ s port hm s' c,
    Inv s → s.is_lent = false → RouterSizedInv portsIn routesIn n s →
    (∀ f ∈ (recordAt (portsIn s'.table.ports) port.val).1.drop
        (recordAt (portsIn s.table.ports) port.val).1.length, f.length ≤ n.length) →
    (Counted.router.Router.take portRoom routeRoom slotRoom rule (recording driver) s port).run =
      ok ((hm, s'), c) →
    Inv s' ∧ s'.is_lent = false ∧ RouterSizedInv portsIn routesIn n s' ∧
    c + pot s' ≤ pot s + takeAmortizedCap n.ports n.routes (slotsIn slots).length MTU.val n.length
  run_timers_extends : ∀ s port s' c,
    (Counted.router.Router.run_timers portRoom routeRoom slotRoom rule (recording driver) s port).run =
      ok (s', c) →
    Recording.PortsExtends (portsIn s.table.ports) (portsIn s'.table.ports)
  take_extends : ∀ s port hm s' c,
    (Counted.router.Router.take portRoom routeRoom slotRoom rule (recording driver) s port).run =
      ok ((hm, s'), c) →
    Recording.PortsExtends (portsIn s.table.ports) (portsIn s'.table.ports)
  take_all_port_mut_extends : ∀ (s : router.Router Ports Routes Slots R) port t,
    (∃ o back, table.Table.port_mut portRoom routeRoom s.table port = ok (o, back) ∧
      ((o = none ∧ t = back none) ∨ ∃ used hm, o = some used ∧
        t = back (some { used with has_more := hm }))) →
    Recording.PortsExtends (portsIn s.table.ports) (portsIn t.ports)
  serve_extends : ∀ s port s' c,
    (Counted.router.Router.serve portRoom routeRoom slotRoom rule (recording driver) s port).run =
      ok (s', c) →
    Recording.PortsExtends (portsIn s.table.ports) (portsIn s'.table.ports)

private def portPullPot {K_pull_total K_pull_exit K_own : Nat}
    (hPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    (port : Usize) (ms : U64) (s : router.Router Ports Routes Slots R) : Nat :=
  match (((portsIn s.table.ports)[port.val]?).bind (·.used)).map (·.link) with
  | none => 0
  | some l => hPlaces.pullPot ms l

private theorem portPullPot_le {K_pull_total K_pull_exit K_own : Nat}
    (hPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    (port : Usize) (ms : U64) {s : router.Router Ports Routes Slots R}
    (hs : RouterBaseInv portsIn slotsIn slots s)
    (hex : ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link) :
    portPullPot driver portsIn hPlaces port ms s ≤ K_pull_total := by
  unfold portPullPot
  cases hg : (portsIn s.table.ports)[port.val]? with
  | none => exact Nat.zero_le _
  | some pt =>
    cases hu : pt.used with
    | none =>
      simp only [Option.bind_some, hu, Option.map_none]
      exact Nat.zero_le _
    | some u =>
      simp only [Option.bind_some, hu, Option.map_some]
      exact hPlaces.pullPot_le ms u.link (hs.ports_inv pt (List.mem_of_getElem? hg) u hu).2
        (hex pt (List.mem_of_getElem? hg) u hu)

private theorem unanswered_amortized_inv (hPorts : Keeps portRoom portsIn)
    {K_pull_total K_pull_exit K_own : Nat}
    (hPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    {s s1 : router.Router Ports Routes Slots R} {port : Usize} {ms : U64}
    {o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason)} {c : Nat}
    (hs : RouterBaseInv portsIn slotsIn slots s)
    (hex : ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    (hrun : (Counted.router.Router.unanswered portRoom routeRoom slotRoom rule (recording driver)
      s port ms).run = ok ((o, s1), c)) :
    c + portPullPot driver portsIn hPlaces port ms s1 ≤
      portPullPot driver portsIn hPlaces port ms s +
        (1 + Counted.table.Table.port_mut.cost + if o.isSome then 0 else K_pull_exit) := by
  unfold Counted.router.Router.unanswered at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨⟨ou, back⟩, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.table.Table.port_mut.bounded portRoom routeRoom s.table port).run_le h2
  have hpm := (Counted.table.Table.port_mut.erase portRoom routeRoom s.table port (ou, back)).mpr ⟨c2, h2⟩
  obtain ⟨hou, hback⟩ := port_mut_at_port portRoom routeRoom portsIn hPorts s.table port hpm
  cases ou with
  | none =>
    obtain ⟨heq, hc3⟩ := pollRunPureInv h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hp0 : portPullPot driver portsIn hPlaces port ms s = 0 := by
      unfold portPullPot; rw [← hou]; rfl
    have hp1 : portPullPot driver portsIn hPlaces port ms { s with table := back none } = 0 := by
      unfold portPullPot; rw [hback none]; rfl
    rw [hp0, hp1]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega
  | some u =>
    obtain ⟨⟨o1, u1⟩, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
    obtain ⟨heq, hc5⟩ := pollRunPureInv h5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hlink := port_mut_some_link_inv portRoom routeRoom portsIn slotsIn slots hPorts hs hpm
    have hexu := port_mut_some_extra_inv portRoom routeRoom portsIn hPorts hex hpm
    have ham := hPlaces.unanswered_amortized u ms o u1 c4 hlink hexu h4
    have hp0 : portPullPot driver portsIn hPlaces port ms s = hPlaces.pullPot ms u.link := by
      unfold portPullPot; rw [← hou]; rfl
    have hp1 : portPullPot driver portsIn hPlaces port ms { s with table := back (some u1) } =
        hPlaces.pullPot ms u1.link := by
      unfold portPullPot; rw [hback (some u1)]; rfl
    rw [hp0, hp1]; omega

/-! ## 3. Amortized `run_timers` and `send_waiting_loop` bounds -/

private theorem end_waits_loop_amortized_inv
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {K_pot_c : Nat} {n : Sizes}
    (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    (port : Usize) (lost : fictionet_core.addresses.Address) (wasAsked : Bool)
    (next : Option queue.Place) (self after : router.Router Ports Routes Slots R)
    (steps : Usize) (c : Nat)
    (hs : Inv self) (hlent : self.is_lent = false) (hsz : RouterSizedInv portsIn routesIn n self)
    (hnext : ∀ p, next = some p → ValidPlace slotsIn self p)
    (hrun : (Counted.router.Router.end_waits_loop portRoom routeRoom slotRoom rule
      (recording driver) next self port lost wasAsked steps).run = ok (after, c)) :
    Inv after ∧ after.is_lent = false ∧ RouterSizedInv portsIn routesIn n after ∧
    hState.asked after ≤ hState.asked self ∧
    c + hState.asked after * failCap n.ports n.routes (slotsIn slots).length MTU.val ≤
      hState.asked self * failCap n.ports n.routes (slotsIn slots).length MTU.val +
        ((slotsIn slots).length - steps.val) * Counted.endWaitsExtraCost +
        (1 + Counted.queue.Queue.len.cost) := by
  generalize hk : (slotsIn slots).length - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps after c with
  | _ k ih =>
    subst hk
    rw [Counted.router.Router.end_waits_loop.eq_def] at hrun
    cases next with
    | none =>
      dsimp only at hrun
      obtain ⟨rfl, rfl⟩ := pollRunPureInv hrun
      exact ⟨hs, hlent, hsz, Nat.le_refl _, by omega⟩
    | some place =>
      dsimp only at hrun
      have hvp := hnext place rfl
      obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc0 := pollRunTickInv h0
      obtain ⟨i, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
      have hc2 := (Counted.queue.Queue.len.bounded slotRoom self.queue).run_le h2
      have hi := queue_len_val_of_inv slotRoom portsIn slotsIn slots hSlots (hInvBase self hs) h2
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h3
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < (slotsIn slots).length := by scalar_tac
        have hstep : (slotsIn slots).length - steps.val = ((slotsIn slots).length - nxt.val) + 1 := by omega
        obtain ⟨sl, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
        have hc4 := (Counted.queue.Queue.slot.bounded slotRoom self.queue place.at).run_le h4
        have hslGet := validPlace_slot_of_run slotRoom slotsIn hSlots hvp h4
        obtain ⟨b, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
        have hc6 := (Counted.router.leaves_by.bounded sl.held.hop port).run_le h6
        obtain ⟨⟨self1, next1⟩, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
        obtain ⟨steps1, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
        obtain ⟨hs1eq, hc10⟩ := pollRunLiftInv h10
        obtain rfl := Library.ok_inj (hnxt.symm.trans hs1eq)
        have hbr : Inv self1 ∧ self1.is_lent = false ∧ RouterSizedInv portsIn routesIn n self1 ∧
            (∀ p, next1 = some p → ValidPlace slotsIn self1 p) ∧
            hState.asked self1 ≤ hState.asked self ∧
            c8 + hState.asked self1 * failCap n.ports n.routes (slotsIn slots).length MTU.val ≤
              hState.asked self * failCap n.ports n.routes (slotsIn slots).length MTU.val +
                Counted.table.leads_to.cost + Counted.queue.Queue.after.cost := by
          cases hcond : (sl.held.is_asked && b) with
          | false =>
            rw [hcond] at h8; simp only [Bool.false_eq_true, ↓reduceIte] at h8
            obtain ⟨next2, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit h8
            have hca := (Counted.queue.Queue.after.bounded slotRoom self.queue place).run_le ha
            have hvp2 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
              slotsIn slots rule hPorts hSlots (hInvBase self hs) hvp ha
            obtain ⟨heq, hcb⟩ := pollRunPureInv hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨hs, hlent, hsz, hvp2, Nat.le_refl _, by omega⟩
          | true =>
            rw [hcond] at h8; simp only [↓reduceIte] at h8
            have hasked : sl.held.is_asked = true := (Bool.and_eq_true _ _ |>.mp hcond).1
            obtain ⟨b1, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit h8
            have hca := (Counted.table.leads_to.bounded sl.held.hop lost).run_le ha
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hb
              obtain ⟨next2, cc, cd, hc, hd, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb
              have hcc := (Counted.queue.Queue.after.bounded slotRoom self.queue place).run_le hc
              have hvp2 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
                slotsIn slots rule hPorts hSlots (hInvBase self hs) hvp hc
              obtain ⟨heq, hcd⟩ := pollRunPureInv hd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact ⟨hs, hlent, hsz, hvp2, Nat.le_refl _, by omega⟩
            | true =>
              simp only [↓reduceIte] at hb
              obtain ⟨⟨next2, self2⟩, cc, cd, hc, hd, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb
              obtain ⟨hs2, hl2, hsz2, hvp2, hcc, hdec⟩ :=
                hState.fail_step self place wasAsked sl next2 self2 cc hs hlent hsz hvp hslGet hasked hc
              obtain ⟨heq, hcd⟩ := pollRunPureInv hd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              have hmul := Nat.mul_le_mul_right (failCap n.ports n.routes (slotsIn slots).length MTU.val) hdec
              rw [Nat.add_mul, Nat.one_mul] at hmul
              exact ⟨hs2, hl2, hsz2, hvp2, by omega, by omega⟩
        obtain ⟨ha1, hla1, hszA, haskIh, hcostIh⟩ :=
          ih ((slotsIn slots).length - nxt.val) (by omega) next1 self1 after nxt c11
            hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2.1 h11 rfl
        refine ⟨ha1, hla1, hszA, Nat.le_trans haskIh hbr.2.2.2.2.1, ?_⟩
        rw [hstep, Nat.add_mul, Nat.one_mul]
        unfold Counted.endWaitsExtraCost at hcostIh ⊢; omega
      · rw [ite_eq_right hlt] at h3
        obtain ⟨rfl, rfl⟩ := pollRunPureInv h3
        exact ⟨hs, hlent, hsz, Nat.le_refl _, by omega⟩

theorem run_timers_amortized_inv
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hInvExtra : ∀ s, Inv s → ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {K_pull_total K_pull_exit K_own : Nat}
    (hPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    {K_pot_c : Nat} {n : Sizes}
    (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    {s s' : router.Router Ports Routes Slots R} {port : Usize} {c : Nat}
    (hs : Inv s) (hlent : s.is_lent = false) (hsz : RouterSizedInv portsIn routesIn n s)
    (hrun : (Counted.router.Router.run_timers portRoom routeRoom slotRoom rule (recording driver)
      s port).run = ok (s', c)) :
    Inv s' ∧ s'.is_lent = false ∧ RouterSizedInv portsIn routesIn n s' ∧
    hState.asked s' ≤ hState.asked s ∧
    c + hState.asked s' * failCap n.ports n.routes (slotsIn slots).length MTU.val ≤
      hState.asked s * failCap n.ports n.routes (slotsIn slots).length MTU.val +
        (896 * (slotsIn slots).length + K_pull_total + K_pull_exit + 5550) := by
  have hKmay : ∀ s0 lost, Bounded (Counted.router.Router.may_ask portRoom routeRoom slotRoom rule
      (recording driver) s0 port lost) (1 + Counted.table.Table.port.cost + 63) :=
    fun s0 lost => Counted.router.Router.may_ask.work_le portRoom routeRoom slotRoom rule
      (recording driver) s0 port lost (fun u => used_may_ask_tight_work u lost)
  have hKns : ∀ s0, Bounded (Counted.router.Router.no_source6 portRoom routeRoom slotRoom rule
      (recording driver) s0 port) (1 + Counted.table.Table.port.cost + 40) :=
    fun s0 => Counted.router.Router.no_source6.work_le portRoom routeRoom slotRoom rule
      (recording driver) s0 port (fun u => (Work.Interface.used_no_source6_work u).mono (by cost_norm; omega))
  have hKknown6 : ∀ (u : interface.Used (Recorded D)),
      Bounded (Counted.interface.Used.known6 u) 9 := by
    intro u
    have hloop : ∀ (m : Nat) (out : Std.Array U128 8#usize) (cache : Slice fictionet_layer_link.nd.Neighbour6) (i : Usize),
        8 - i.val = m → i.val ≤ 8 →
        Bounded (Counted.interface.Used.known6_loop out cache i) m := by
      intro m; induction m with
      | zero =>
        intro out cache i hm hle
        rw [Counted.interface.Used.known6_loop.eq_def]
        have hge : ¬ ((i < Slice.len cache) && (i < 8#usize)) := by scalar_tac
        rw [ite_eq_right hge]; exact Bounded.pure_le _ _
      | succ m ih =>
        intro out cache i hm hle
        rw [Counted.interface.Used.known6_loop.eq_def]
        dsimp only
        bound_ite
        · refine Bounded.bind_tick_sub ?_ (by omega)
          apply Bounded.bind_lift; intro n _
          refine Bounded.bind_sub (by cases n.entry.reach <;> exact Bounded.pure_le _ 0) (fun _ _ _ => ?_) (by omega)
          refine Bounded.bind_sub (K₁ := 0) (Bounded.ite_same (fun _ => Bounded.lift _) (fun _ => Bounded.pure_le _ _))
            (fun out1 _ _ => ?_) (by omega)
          apply Bounded.bind_lift; intro i2 hi2
          have hi2v : i2.val = i.val + 1 := by rw [Library.add_val hi2]; rfl
          exact (ih out1 cache i2 (by omega) (by omega)).mono (by omega)
        · exact Bounded.pure_le _ _
    unfold Counted.interface.Used.known6
    refine Bounded.bind_tick_sub ?_ (by omega)
    apply Bounded.bind_lift; intro cache _
    exact (hloop 8 _ cache 0#usize (by scalar_tac) (by scalar_tac)).mono (by omega)
  have hKhas6 : ∀ (k6 : Std.Array U128 8#usize) (hop : fictionet_core.addresses.Address),
      Bounded (Counted.router.has6 k6 hop) 9 := by
    intro k6 hop
    have hloop : ∀ (m : Nat) (addr : U128) (i : Usize), 8 - i.val = m → i.val ≤ 8 →
        Bounded (Counted.router.has6_loop k6 addr i) m := by
      intro m; induction m with
      | zero =>
        intro addr i hm hle
        rw [Counted.router.has6_loop.eq_def, ite_eq_right (by scalar_tac)]
        exact Bounded.pure_le _ _
      | succ m ih =>
        intro addr i hm hle
        rw [Counted.router.has6_loop.eq_def, ite_eq_left (by scalar_tac)]
        refine Bounded.bind_tick_sub ?_ (by omega)
        apply Bounded.bind_lift; intro v _
        bound_ite
        · exact Bounded.pure_le _ _
        · apply Bounded.bind_lift; intro i2 hi2
          have hi2v : i2.val = i.val + 1 := by rw [Library.add_val hi2]; rfl
          exact (ih addr i2 (by omega) (by omega)).mono (by omega)
    unfold Counted.router.has6
    refine Bounded.bind_tick_sub ?_ (by omega)
    cases hop with
    | V4 _ => exact Bounded.pure_le _ _
    | V6 a =>
      apply Bounded.bind_lift; intro addr _
      bound_ite
      · exact Bounded.pure_le _ _
      · exact (hloop 8 addr 0#usize (by scalar_tac) (by scalar_tac)).mono (by omega)
  have hEwe := endWaitsExtraCost_le
  have hloop : ∀ ms (known6 : Std.Array U128 8#usize) (s0 s1 : router.Router Ports Routes Slots R) c0,
      Inv s0 → s0.is_lent = false → RouterSizedInv portsIn routesIn n s0 →
      ms.val ≤ s0.table.now.micros.val.toNat / 1000 →
      (Counted.router.Router.run_timers_loop portRoom routeRoom slotRoom rule (recording driver)
        ms s0 port known6).run = ok (s1, c0) →
      Inv s1 ∧ s1.is_lent = false ∧ RouterSizedInv portsIn routesIn n s1 ∧
      hState.asked s1 ≤ hState.asked s0 ∧
      c0 + portPullPot driver portsIn hPlaces port ms s1 +
          hState.asked s1 * failCap n.ports n.routes (slotsIn slots).length MTU.val ≤
        portPullPot driver portsIn hPlaces port ms s0 +
          hState.asked s0 * failCap n.ports n.routes (slotsIn slots).length MTU.val +
          hState.notices port s0 * (1 + (1 + Counted.table.Table.port_mut.cost) +
            (1 + (1 + Counted.table.Table.port.cost + 63) +
              Counted.queue.Queue.impl.first.cost +
              (slotsIn slots).length * Counted.endWaitsExtraCost +
              (1 + Counted.queue.Queue.len.cost))) +
          (1 + Counted.table.Table.port_mut.cost + K_pull_exit) := by
    intro ms known6 s0 s1 c0 hs0 hl0 hsz0 hms0 hl
    generalize hk : hState.notices port s0 = k
    induction k using Nat.strong_induction_on generalizing s0 s1 c0 with
    | _ k ih =>
      subst hk; rw [Counted.router.Router.run_timers_loop.eq_def] at hl
      obtain ⟨⟨o, sa⟩, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit hl
      have hca := unanswered_amortized_inv driver portRoom routeRoom slotRoom
        portsIn slotsIn slots rule hPorts hPlaces (hInvBase s0 hs0) (hInvExtra s0 hs0) ha
      obtain ⟨hsa, hla, hsza, hnowA, haskA, hnotA⟩ := hState.unanswered_step port ms s0 o sa ca hs0 hl0 hsz0 hms0 ha
      cases o with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hca
        obtain ⟨rfl, rfl⟩ := pollRunPureInv hb
        have hm := Nat.mul_le_mul_right (failCap n.ports n.routes (slotsIn slots).length MTU.val) haskA
        exact ⟨hsa, hla, hsza, haskA, by omega⟩
      | some p =>
        obtain ⟨hop, silent⟩ := p
        simp only [Option.isSome_some, ↓reduceIte, Nat.add_zero] at hca
        obtain ⟨_, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb
        have hc2 := pollRunTickInv h2
        have hstep_ew : ∀ {sb : router.Router Ports Routes Slots R} {c4 c5 extra : Nat},
            (silent = .NoAnswer → extra = 0) →
            (silent = .NoSource → extra ≤ 9) →
            (silent = .PlaceNeeded → extra = 0) →
            (Counted.router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver)
              sa port hop silent).run = ok (sb, c4) →
            (Counted.router.Router.run_timers_loop portRoom routeRoom slotRoom rule (recording driver)
              ms sb port known6).run = ok (s1, c5) →
            Inv s1 ∧ s1.is_lent = false ∧ RouterSizedInv portsIn routesIn n s1 ∧
            hState.asked s1 ≤ hState.asked s0 ∧
            ca + (c2 + (extra + (c4 + c5))) + portPullPot driver portsIn hPlaces port ms s1 +
                hState.asked s1 * failCap n.ports n.routes (slotsIn slots).length MTU.val ≤
              portPullPot driver portsIn hPlaces port ms s0 +
                hState.asked s0 * failCap n.ports n.routes (slotsIn slots).length MTU.val +
                hState.notices port s0 * (1 + (1 + Counted.table.Table.port_mut.cost) +
                  (1 + (1 + Counted.table.Table.port.cost + 63) +
                    Counted.queue.Queue.impl.first.cost +
                    (slotsIn slots).length * Counted.endWaitsExtraCost +
                    (1 + Counted.queue.Queue.len.cost))) +
                (1 + Counted.table.Table.port_mut.cost + K_pull_exit) := by
          intro sb c4 c5 extra hexA hexS hexP h4 h5
          have hew : Inv sb ∧ sb.is_lent = false ∧ RouterSizedInv portsIn routesIn n sb ∧
              hState.asked sb ≤ hState.asked sa ∧
              extra + c4 + hState.asked sb * failCap n.ports n.routes (slotsIn slots).length MTU.val ≤
                hState.asked sa * failCap n.ports n.routes (slotsIn slots).length MTU.val +
                  (1 + (1 + Counted.table.Table.port.cost + 63) +
                    Counted.queue.Queue.impl.first.cost +
                    (slotsIn slots).length * Counted.endWaitsExtraCost +
                    (1 + Counted.queue.Queue.len.cost)) := by
            unfold Counted.router.Router.end_waits at h4
            obtain ⟨_, e0, e1, he0, he1, rfl⟩ := _root_.Counted.run_bind_inv_explicit h4
            have hte0 := pollRunTickInv he0
            obtain ⟨wa, e2, e3, he2, he3, rfl⟩ := _root_.Counted.run_bind_inv_explicit he1
            have hte2 : extra + e2 ≤ 1 + Counted.table.Table.port.cost + 63 := by
              cases silent with
              | NoAnswer => have := (hKmay sa hop).run_le he2; have := hexA rfl; omega
              | NoSource => have := (hKns sa).run_le he2; have := hexS rfl; omega
              | PlaceNeeded => obtain ⟨_, rfl⟩ := pollRunPureInv he2; have := hexP rfl; omega
            obtain ⟨next, e4, e5, he4, he5, rfl⟩ := _root_.Counted.run_bind_inv_explicit he3
            have hte4 := (Counted.queue.Queue.impl.first.bounded slotRoom sa.queue).run_le he4
            have hfirst := validPlace_first_of_run driver portRoom routeRoom slotRoom portsIn routesIn
              slotsIn slots rule hPorts hSlots (hInvBase sa hsa) he4
            obtain ⟨hsb, hlb, hszb, haskB, hce5⟩ := end_waits_loop_amortized_inv driver portRoom routeRoom
              slotRoom portsIn routesIn slotsIn slots rule hInvBase hPorts hSlots hState port hop wa next
              sa sb 0#usize e5 hsa hla hsza hfirst he5
            have h0v : (0#usize : Usize).val = 0 := rfl; rw [h0v, Nat.sub_zero] at hce5
            exact ⟨hsb, hlb, hszb, haskB, by omega⟩
          obtain ⟨hnowB, hlinkB⟩ := hState.end_waits_port_link_eq port sa hop silent sb c4 hsa hla hsza h4
          have hpotEq : portPullPot driver portsIn hPlaces port ms sb =
              portPullPot driver portsIn hPlaces port ms sa := by
            unfold portPullPot; rw [hlinkB]
          have hnotB := hState.end_waits_notices_le port sa hop silent sb c4 hsa hla hsza h4
          have hlt := Nat.lt_of_le_of_lt hnotB (hnotA rfl)
          obtain ⟨hs1, hl1, hsz1, hask1, hc5⟩ :=
            ih (hState.notices port sb) hlt sb s1 c5 hew.1 hew.2.1 hew.2.2.1 (by rw [hnowB, hnowA]; exact hms0) h5 rfl
          have hmN := Nat.mul_le_mul_right (1 + (1 + Counted.table.Table.port_mut.cost) +
              (1 + (1 + Counted.table.Table.port.cost + 63) +
                Counted.queue.Queue.impl.first.cost +
                (slotsIn slots).length * Counted.endWaitsExtraCost +
                (1 + Counted.queue.Queue.len.cost))) hlt
          rw [Nat.succ_mul] at hmN
          have hmA := Nat.mul_le_mul_right (failCap n.ports n.routes (slotsIn slots).length MTU.val) haskA
          exact ⟨hs1, hl1, hsz1, Nat.le_trans hask1 (Nat.le_trans hew.2.2.2.1 haskA), by omega⟩
        obtain ⟨b, cb0, cb1, hb0, hb1, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
        cases silent with
        | NoAnswer =>
          obtain ⟨rfl, rfl⟩ := pollRunPureInv hb0
          simp only [Bool.false_eq_true, ↓reduceIte] at hb1
          obtain ⟨sb, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb1
          simpa only [Nat.zero_add] using hstep_ew (extra := 0) (fun _ => rfl) (by intro h; cases h) (by intro h; cases h) h4 h5
        | PlaceNeeded =>
          obtain ⟨rfl, rfl⟩ := pollRunPureInv hb0
          simp only [Bool.false_eq_true, ↓reduceIte] at hb1
          obtain ⟨sb, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb1
          simpa only [Nat.zero_add] using hstep_ew (extra := 0) (by intro h; cases h) (by intro h; cases h) (fun _ => rfl) h4 h5
        | NoSource =>
          obtain ⟨rfl, rfl⟩ := pollRunPureInv hb0
          simp only [↓reduceIte] at hb1
          obtain ⟨b1, ch6, cb2, hh6, hb2, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb1
          have hch6 := (hKhas6 known6 hop).run_le hh6
          cases b1 with
          | true =>
            simp only [↓reduceIte] at hb2
            have hlt := hnotA rfl
            obtain ⟨hs1, hl1, hsz1, hask1, hc5⟩ :=
              ih (hState.notices port sa) hlt sa s1 cb2 hsa hla hsza (by rw [hnowA]; exact hms0) hb2 rfl
            have hmN := Nat.mul_le_mul_right (1 + (1 + Counted.table.Table.port_mut.cost) +
                (1 + (1 + Counted.table.Table.port.cost + 63) +
                  Counted.queue.Queue.impl.first.cost +
                  (slotsIn slots).length * Counted.endWaitsExtraCost +
                  (1 + Counted.queue.Queue.len.cost))) hlt
            rw [Nat.succ_mul] at hmN
            have hmA := Nat.mul_le_mul_right (failCap n.ports n.routes (slotsIn slots).length MTU.val) haskA
            exact ⟨hs1, hl1, hsz1, Nat.le_trans hask1 haskA, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hb2
            obtain ⟨sb, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb2
            simpa only [Nat.zero_add] using hstep_ew (extra := ch6) (by intro h; cases h) (fun _ => hch6) (by intro h; cases h) h4 h5
  unfold Counted.router.Router.run_timers at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨ms, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.table.Table.now_ms.bounded portRoom routeRoom s.table).run_le h2
  have hmsNat := (Counted.table.Table.now_ms.erase portRoom routeRoom s.table ms).mpr ⟨c2, h2⟩
  obtain ⟨ms0, hms0, hms0v⟩ := Table.now_ms_spec portRoom routeRoom s.table
  obtain rfl := Library.ok_inj (hmsNat.symm.trans hms0)
  obtain ⟨⟨o, back⟩, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hc4 := (Counted.table.Table.port_mut.bounded portRoom routeRoom s.table port).run_le h4
  have hpmRaw := (Counted.table.Table.port_mut.erase portRoom routeRoom s.table port (o, back)).mpr ⟨c4, h4⟩
  obtain ⟨⟨t, known6⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
  have htStep : Inv { s with table := t } ∧ RouterSizedInv portsIn routesIn n { s with table := t } ∧
      t.now = s.table.now ∧
      hState.notices port { s with table := t } ≤ hState.notices port s ∧
      hState.asked { s with table := t } ≤ hState.asked s ∧ c6 ≤ 9 := by
    cases o with
    | none =>
      obtain ⟨heq, hc6⟩ := pollRunPureInv h6
      obtain ⟨rfl, _⟩ := Prod.mk.inj heq
      have h := hState.run_timers_port_mut_step s port (back none) hs hlent hsz
        ⟨none, back, hpmRaw, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by omega⟩
    | some used =>
      dsimp only at h6
      obtain ⟨⟨wk, blk⟩, cwb, c6', hwb, h6', rfl⟩ := _root_.Counted.run_bind_inv_explicit h6
      have hwb_spec : cwb = 0 ∧
          ((used.is_blocked = true ∧ wk = 0#u64 ∧ blk = false) ∨
           (used.is_blocked = false ∧ wk = used.wake ∧ blk = used.is_blocked)) := by
        cases hb : used.is_blocked <;> rw [hb] at hwb
        · simp only [Bool.false_eq_true, ↓reduceIte] at hwb
          obtain ⟨heq, rfl⟩ := pollRunPureInv hwb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
        · simp only [↓reduceIte] at hwb
          obtain ⟨heq, rfl⟩ := pollRunPureInv hwb
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨rfl, hwb_cases⟩ := hwb_spec
      have hstep_c6 : t = back (some { used with wake := wk, is_blocked := blk }) ∧ c6' ≤ 9 := by
        split at h6'
        · obtain ⟨_, ck, cp, hk, hp, rfl⟩ := _root_.Counted.run_bind_inv_explicit h6'
          have hck := (hKknown6 { used with wake := wk, is_blocked := blk }).run_le hk
          obtain ⟨heq, hcp⟩ := pollRunPureInv hp
          exact ⟨(Prod.mk.inj heq).1, by omega⟩
        · obtain ⟨heq, hcp⟩ := pollRunPureInv h6'
          exact ⟨(Prod.mk.inj heq).1, by omega⟩
      obtain ⟨rfl, hc6'⟩ := hstep_c6
      rcases hwb_cases with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
      · have h := hState.run_timers_port_mut_step s port _ hs hlent hsz
          ⟨some used, back, hpmRaw, Or.inr ⟨used, rfl, Or.inl rfl⟩⟩
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by omega⟩
      · have hu_eq : { used with wake := used.wake, is_blocked := used.is_blocked } = used := by cases used; rfl
        rw [hu_eq]
        have h := hState.run_timers_port_mut_step s port _ hs hlent hsz
          ⟨some used, back, hpmRaw, Or.inr ⟨used, rfl, Or.inr rfl⟩⟩
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by omega⟩
  obtain ⟨hs', hl', hsz', hask', hc7⟩ := hloop ms known6 { s with table := t } s' c7 htStep.1 hlent htStep.2.1
    (by dsimp only; rw [htStep.2.2.1]; omega) h7
  have hPot0 := portPullPot_le driver portsIn slotsIn slots hPlaces port ms (hInvBase _ htStep.1) (hInvExtra _ htStep.1)
  have hN := Nat.le_trans htStep.2.2.2.1 (hState.notices_le s port hs)
  have hmA := Nat.mul_le_mul_right (failCap n.ports n.routes (slotsIn slots).length MTU.val) htStep.2.2.2.2.1
  have hfix : 1 + Counted.table.Table.now_ms.cost + Counted.table.Table.port_mut.cost ≤ 12 ∧
      1 + Counted.table.Table.port_mut.cost ≤ 6 ∧
      1 + Counted.table.Table.port.cost ≤ 6 ∧
      Counted.queue.Queue.impl.first.cost + (1 + Counted.queue.Queue.len.cost) ≤ 12 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (cost_norm; omega)
  have hS : (slotsIn slots).length * Counted.endWaitsExtraCost ≤ (slotsIn slots).length * 16 :=
    Nat.mul_le_mul_left _ hEwe
  have hM : 1 + (1 + Counted.table.Table.port_mut.cost) +
      (1 + (1 + Counted.table.Table.port.cost + 63) +
        Counted.queue.Queue.impl.first.cost +
        (slotsIn slots).length * Counted.endWaitsExtraCost +
        (1 + Counted.queue.Queue.len.cost)) ≤ 16 * (slotsIn slots).length + 98 := by omega
  have hmN := Nat.mul_le_mul hN hM
  refine ⟨hs', hl', hsz', Nat.le_trans hask' htStep.2.2.2.2.1, ?_⟩
  omega

theorem send_waiting_for_loop_amortized_inv
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {K_pot_c : Nat} {n : Sizes}
    (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    (port : Usize) (asked : Bool) (next : Option queue.Place)
    (self after : router.Router Ports Routes Slots R) (bOut : Bool)
    (steps : Usize) (c : Nat)
    (hs : Inv self) (hlent : self.is_lent = false) (hsz : RouterSizedInv portsIn routesIn n self)
    (hnext : ∀ p, next = some p → ValidPlace slotsIn self p)
    (hrun : (Counted.router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule
      (recording driver) next self port asked steps).run = ok ((bOut, after), c)) :
    Inv after ∧ after.is_lent = false ∧ RouterSizedInv portsIn routesIn n after ∧
    hState.pot after ≤ hState.pot self ∧
    c + hState.pot after ≤
      hState.pot self + ((slotsIn slots).length - steps.val) * Counted.sendWaitingAmortizedStepCost 186 +
        (1 + Counted.queue.Queue.len.cost) := by
  generalize hk : (slotsIn slots).length - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps bOut after c with
  | _ k ih =>
    subst hk
    rw [Counted.router.Router.send_waiting_for_loop.eq_def] at hrun
    cases next with
    | none =>
      dsimp only at hrun
      obtain ⟨heq, rfl⟩ := pollRunPureInv hrun
      obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact ⟨hs, hlent, hsz, Nat.le_refl _, by omega⟩
    | some place =>
      dsimp only at hrun
      have hvp := hnext place rfl
      obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc0 := pollRunTickInv h0
      obtain ⟨i, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
      have hc2 := (Counted.queue.Queue.len.bounded slotRoom self.queue).run_le h2
      have hi := queue_len_val_of_inv slotRoom portsIn slotsIn slots hSlots (hInvBase self hs) h2
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h3
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < (slotsIn slots).length := by scalar_tac
        have hstep : (slotsIn slots).length - steps.val = ((slotsIn slots).length - nxt.val) + 1 := by omega
        obtain ⟨steps1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
        obtain ⟨hs1eq, hc4⟩ := pollRunLiftInv h4
        obtain rfl := Library.ok_inj (hnxt.symm.trans hs1eq)
        obtain ⟨sl, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
        have hc6 := (Counted.queue.Queue.slot.bounded slotRoom self.queue place.at).run_le h6
        have hslGet := validPlace_slot_of_run slotRoom slotsIn hSlots hvp h6
        by_cases hneq : (sl.held.is_asked != asked) = true
        · rw [ite_eq_left hneq] at h7
          obtain ⟨next1, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
          have hca := (Counted.queue.Queue.after.bounded slotRoom self.queue place).run_le ha
          have hvp1 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
            slotsIn slots rule hPorts hSlots (hInvBase self hs) hvp ha
          obtain ⟨ha1, hla1, hszA, hpotIh, hcostIh⟩ :=
            ih ((slotsIn slots).length - nxt.val) (by omega) next1 self after bOut nxt cb
              hs hlent hsz hvp1 hb rfl
          refine ⟨ha1, hla1, hszA, hpotIh, ?_⟩
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.sendWaitingAmortizedStepCost at hcostIh ⊢; omega
        · rw [ite_eq_right hneq] at h7
          have hcond : sl.held.is_asked = true ∨ (!asked) = true := by
            cases ha : sl.held.is_asked <;> cases hb : asked <;> simp [ha, hb] at hneq ⊢
          obtain ⟨b, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
          have hc8 := (Counted.router.leaves_by.bounded sl.held.hop port).run_le h8
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h9
            obtain ⟨next1, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
            have hca := (Counted.queue.Queue.after.bounded slotRoom self.queue place).run_le ha
            have hvp1 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
              slotsIn slots rule hPorts hSlots (hInvBase self hs) hvp ha
            obtain ⟨ha1, hla1, hszA, hpotIh, hcostIh⟩ :=
              ih ((slotsIn slots).length - nxt.val) (by omega) next1 self after bOut nxt cb
                hs hlent hsz hvp1 hb rfl
            refine ⟨ha1, hla1, hszA, hpotIh, ?_⟩
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.sendWaitingAmortizedStepCost at hcostIh ⊢; omega
          | true =>
            simp only [↓reduceIte] at h9
            obtain ⟨⟨s1, self1⟩, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
            cases s1 with
            | Ended «end» =>
              obtain ⟨⟨next1, self2⟩, cc, cd, hc, hd, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb
              obtain ⟨hs2, hl2, hsz2, hvp2, hpot2, hcost2⟩ :=
                hState.send_from_ended_step self place sl (!asked) «end» self1 next1 self2 ca cc
                  hs hlent hsz hvp hslGet hcond ha hc
              obtain ⟨ha1, hla1, hszA, hpotIh, hcostIh⟩ :=
                ih ((slotsIn slots).length - nxt.val) (by omega) next1 self2 after bOut nxt cd
                  hs2 hl2 hsz2 hvp2 hd rfl
              refine ⟨ha1, hla1, hszA, Nat.le_trans hpotIh hpot2, ?_⟩
              rw [hstep, Nat.add_mul, Nat.one_mul]
              unfold Counted.sendWaitingAmortizedStepCost at hcostIh ⊢; omega
            | Waits =>
              obtain ⟨hs1, hl1, hsz1, hvp1, hpot1, hcost1⟩ :=
                hState.send_from_waits_blocked_step self place sl (!asked) .Waits self1 ca
                  hs hlent hsz hvp hslGet hcond (Or.inl rfl) ha
              obtain ⟨next1, cc, cd, hc, hd, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb
              have hcc := (Counted.queue.Queue.after.bounded slotRoom self1.queue place).run_le hc
              have hvp2 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
                slotsIn slots rule hPorts hSlots (hInvBase self1 hs1) hvp1 hc
              obtain ⟨ha1, hla1, hszA, hpotIh, hcostIh⟩ :=
                ih ((slotsIn slots).length - nxt.val) (by omega) next1 self1 after bOut nxt cd
                  hs1 hl1 hsz1 hvp2 hd rfl
              refine ⟨ha1, hla1, hszA, Nat.le_trans hpotIh hpot1, ?_⟩
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.sendWaitingAmortizedStepCost at hcostIh ⊢; omega
            | Ask =>
              obtain ⟨hs1, hl1, hsz1, hvp1, hpot1, hcost1⟩ :=
                hState.send_from_waits_blocked_step self place sl (!asked) .Ask self1 ca
                  hs hlent hsz hvp hslGet hcond (Or.inr (Or.inl rfl)) ha
              obtain ⟨next1, cc, cd, hc, hd, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb
              have hcc := (Counted.queue.Queue.after.bounded slotRoom self1.queue place).run_le hc
              have hvp2 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
                slotsIn slots rule hPorts hSlots (hInvBase self1 hs1) hvp1 hc
              obtain ⟨ha1, hla1, hszA, hpotIh, hcostIh⟩ :=
                ih ((slotsIn slots).length - nxt.val) (by omega) next1 self1 after bOut nxt cd
                  hs1 hl1 hsz1 hvp2 hd rfl
              refine ⟨ha1, hla1, hszA, Nat.le_trans hpotIh hpot1, ?_⟩
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.sendWaitingAmortizedStepCost at hcostIh ⊢; omega
            | Blocked =>
              obtain ⟨hs1, hl1, hsz1, _, hpot1, hcost1⟩ :=
                hState.send_from_waits_blocked_step self place sl (!asked) .Blocked self1 ca
                  hs hlent hsz hvp hslGet hcond (Or.inr (Or.inr rfl)) ha
              obtain ⟨heq, hcb⟩ := pollRunPureInv hb
              obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              refine ⟨hs1, hl1, hsz1, hpot1, ?_⟩
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.sendWaitingAmortizedStepCost; omega
      · rw [ite_eq_right hlt] at h3
        obtain ⟨heq, rfl⟩ := pollRunPureInv h3
        obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        exact ⟨hs, hlent, hsz, Nat.le_refl _, by omega⟩

end PollLoops

end RouterProofs.Top
