import RouterProofs.Top.BridgePollSettle
import RouterProofs.Top.BridgeSimple
import RouterProofs.Effect.Router.Poll
import RouterProofs.Effect.Router.HostDevice

/-! # Top-level `PollInv` totality for `take`, `take_all`, `send_own`, `serve`, `poll`, and `Device::send`

Proves:
- `take_poll_ok`, `take_all_poll_ok`, `send_own_poll_ok`, `serve_poll_ok`
- `poll_total_and_inv` and `send_total_and_inv`
- `uncountedTotality_pollReachInv` (full `Top.UncountedTotality` over `PollReachInv`)
- `stepPreserves_poll_pollReachInv` and `stepPreserves_send_pollReachInv` -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Places (placesMem)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

section PollTop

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

/-! ## 1. `take`, `take_all`, `send_own`, `serve` -/

theorem take_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false) :
    ∃ hm after, router.Router.take portRoom routeRoom slotRoom rule (recording driver) s port = ok (hm, after) ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  unfold router.Router.take
  obtain ⟨came, s1, hrf, hs1, hlent1, hfitPkt⟩ :=
    receive_frame_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots hWork hPlaces port hs hlent
  simp only [hrf, Std.bind_ok, Std.uncurry_apply_pair]
  cases came with
  | NoFrame => exact ⟨false, s1, rfl, hs1, hlent1⟩
  | Nothing =>
    obtain ⟨s2, hmg, hs2, hl2⟩ :=
      may_go_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts port hs1
    exact ⟨true, s2, by simp [hmg], hs2, hl2.trans hlent1⟩
  | Malformed =>
    obtain ⟨t1, hcnt, hs2⟩ := table_count_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts (.Port port) .Malformed hs1
    exact ⟨true, { s1 with table := t1 }, by simp [hcnt], hs2, hlent1⟩
  | Packet isForOne =>
    have hfit1 : AtHandFit slotRoom s1 := hfitPkt isForOne rfl
    cases isForOne with
    | true =>
      obtain ⟨s2, hp, hs2, hl2⟩ :=
        pass_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hRep hWork hPlaces true hs1 hfit1
      exact ⟨true, s2, by simp [hp], hs2, hl2⟩
    | false =>
      obtain ⟨_, _, hv1, _⟩ := hs1.reach.base.queue_valid
      have hhand1 := Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt
      obtain ⟨hlen1, _⟩ := hfit1.2 _ hhand1
      obtain ⟨octs1, hocts1, _, _⟩ := Effect.Memory.slot_octets_ok _ hlen1
      obtain ⟨o1, hread1, _⟩ := header_read_total octs1
      obtain ⟨bm, hbm⟩ : ∃ bm, router.Router.is_for_many portRoom routeRoom slotRoom rule (recording driver) s1 = ok bm := by
        unfold router.Router.is_for_many
        rw [hhand1, Std.bind_ok, hocts1, Std.bind_ok, hread1, Std.bind_ok]
        cases o1 with
        | none => exact ⟨false, rfl⟩
        | some seen1 =>
          exact table_is_for_many_poll_ok portRoom routeRoom portsIn hPorts s1.table seen1
      rw [hbm, Std.bind_ok]
      cases bm with
      | true =>
        obtain ⟨s2, hp, hs2, hl2⟩ :=
          pass_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
            hPorts hRoutes hSlots hRep hWork hPlaces true hs1 hfit1
        exact ⟨true, s2, by simp [hp], hs2, hl2⟩
      | false =>
        obtain ⟨t1, hcnt, hs2⟩ := table_count_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts (.Port port) .Unrouted hs1
        exact ⟨true, { s1 with table := t1 }, by simp [hcnt], hs2, hlent1⟩

theorem take_all_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false) :
    ∃ after, router.Router.take_all portRoom routeRoom slotRoom rule (recording driver) s port = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  obtain ⟨after, hta, hafter, hlentA⟩ :=
    Effect.Router.take_all_ok portRoom routeRoom slotRoom rule (recording driver)
      (Inv := fun x => PollInv portsIn slotsIn slots numPorts routes x ∧ x.is_lent = false)
      (fun x _ => by obtain ⟨n, hn, _⟩ := Queue.len_spec hSlots x.queue; exact ⟨n, hn⟩)
      (fun x p hx => by
        obtain ⟨hm, x1, ht, hx1, hl1⟩ :=
          take_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
            hPorts hRoutes hSlots hRep hWork hPlaces p hx.1 hx.2
        exact ⟨hm, x1, ht, hx1, hl1⟩)
      (fun x p hx => by
        obtain ⟨o, back, hpm, hnone, hsome⟩ :=
          pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts p hx.1
        exact ⟨o, back, hpm, fun hn => ⟨hnone hn, hx.2⟩, fun used hm hu => by
          obtain ⟨hmtu, hlink, hextra, hnow, hlim, hupd⟩ := hsome used hu
          exact ⟨hupd { used with has_more := hm } hmtu hlink hextra hnow hlim, hx.2⟩⟩)
      s port ⟨hs, hlent⟩
  exact ⟨after, hta, hafter, hlentA⟩

theorem send_own_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false) :
    ∃ after, router.Router.send_own portRoom routeRoom slotRoom rule (recording driver) s port = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  unfold router.Router.send_own
  obtain ⟨ms, hms, hmsv⟩ := Table.now_ms_spec portRoom routeRoom s.table
  obtain ⟨o, back, hpm, hnone, hsome⟩ :=
    pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
  let InvU (u : Used (Recorded D)) : Prop :=
    u.device_mtu.val ≤ MTU.val ∧ PlacesLinkInv u.link ∧ ExtraSettleInv u.link ∧
    u.link.now.val ≤ ms.val ∧ u.limit.tokens.val ≤ 10
  have hWr := Recording.working_recording hWork
  simp only [hms, hpm, Std.bind_ok, Std.uncurry_apply_pair]
  cases o with
  | none => exact ⟨{ s with table := back none }, rfl, hnone rfl, hlent⟩
  | some used =>
    obtain ⟨hmtu, hlink, hextra, hnow, hlim, hupd⟩ := hsome used rfl
    obtain ⟨used', hloop, hu'⟩ := Effect.Router.send_own_loop_ok (recording driver)
      (InvU := InvU) (fun u => hPlaces.ownMeasure ms u.link) back ms s.table.now
      (fun u hu => by
        obtain ⟨o1, l1, hprep, hlinv1, hextra1, hlnow1, hemit⟩ :=
          hPlaces.prepare_emit_ok u.link ms hu.2.1 hu.2.2.1
        have hnow1 : l1.now.val ≤ ms.val := by have := hu.2.2.2.1; omega
        refine ⟨o1, l1, hprep, fun _ => ⟨hu.1, hlinv1, hextra1, hnow1, hu.2.2.2.2⟩, fun own hown => ?_⟩
        obtain ⟨⟨o2, tback⟩, htr⟩ := hWr.transmit u.device s.table.now own.len
        have hdefOk : ∀ (d' : Recorded D), ∃ l2,
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
              placesMem l1 ms = ok l2 ∧ InvU { u with device := d', link := l2 } := fun d' => by
          let l2 := LinkEffect.markDeferred (LinkEffect.advancedLink l1 ms)
          have hdef : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
              placesMem l1 ms = ok l2 := LinkEffect.deferred_eq placesMem l1 ms
          have hlinv2 := Effect.Interface.places_deferred_inv hlinv1 hdef
          have hextra2 := places_deferred_extra_inv hextra1 hdef
          have hnow2 : l2.now.val ≤ ms.val := by
            have h1 : l2.now.val = max (min ms.val (U64.max - 1)) l1.now.val :=
              LinkEffect.advancedNow_val l1.now ms
            omega
          exact ⟨l2, hdef, hu.1, hlinv2, hextra2, hnow2, hu.2.2.2.2⟩
        refine ⟨o2, tback, htr, fun _ => hdefOk (tback none), fun out _ =>
          ⟨fun _ => hdefOk (tback (some out)), fun _ s0 hs0len => ?_⟩⟩
        obtain ⟨l2, s2, hemit2, hlinv2, hextra2, hlnow2, hdec⟩ := hemit own hown s0 hs0len
        have hnow2 : l2.now.val ≤ ms.val := by omega
        refine ⟨l2, s2, hemit2, fun d0 => ?_⟩
        obtain ⟨d1, hsd⟩ := hWr.send d0
        exact ⟨d1, hsd, ⟨hu.1, hlinv2, hextra2, hnow2, hu.2.2.2.2⟩, hdec⟩)
      used ⟨hmtu, hlink, hextra, by omega, hlim⟩
    exact ⟨{ s with table := back (some used') }, by simp [hloop],
      hupd used' hu'.1 hu'.2.1 hu'.2.2.1 (by omega) hu'.2.2.2.2, hlent⟩

theorem serve_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false) :
    ∃ after, router.Router.serve portRoom routeRoom slotRoom rule (recording driver) s port = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  obtain ⟨o, back, hpm, hnone, hsome⟩ :=
    pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
  obtain ⟨after, hsv, hafter, hlentA⟩ :=
    Effect.Router.serve_ok portRoom routeRoom slotRoom rule (recording driver)
      (Inv := fun x => PollInv portsIn slotsIn slots numPorts routes x ∧ x.is_lent = false)
      s port ⟨hs, hlent⟩
      ⟨o, back, hpm, fun hn => ⟨hnone hn, hlent⟩, fun used hu => by
        obtain ⟨hmtu, hlink, hextra, hnow, hlim, hupd⟩ := hsome used hu
        have hunb := LinkEffect.unblocked_eq placesMem used.link
        have hlinv1 := Effect.Interface.places_unblocked_inv hlink hunb
        have hextra1 := places_unblocked_extra_inv hextra hunb
        exact ⟨_, hunb, hupd _ hmtu hlinv1 hextra1 hnow hlim, hlent⟩⟩
      (fun x hx => by
        obtain ⟨x1, hsw, hx1, hl1⟩ :=
          send_waiting_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
            hPorts hSlots hWork hPlaces port hx.1
        exact ⟨x1, hsw, hx1, hl1.trans hx.2⟩)
      (fun x hx => by
        obtain ⟨x1, hso, hx1, hl1⟩ :=
          send_own_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
            hPorts hWork hPlaces port hx.1 hx.2
        exact ⟨x1, hso, hx1, hl1⟩)
  exact ⟨after, hsv, hafter, hlentA⟩

/-! ## 2. Top-level totality and invariant preservation for `Router::poll` and `Device::send` -/

theorem poll_total_and_inv {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (now : Instant)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ after, router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after := by
  have hs0 : PollInv portsIn slotsIn slots numPorts routes { s with is_lent := false } := by
    obtain ⟨w, f, hv, hfit⟩ := hs.reach.base.queue_valid
    exact {
      reach := {
        base := {
          slots_len := hs.reach.base.slots_len
          ports_inv := hs.reach.base.ports_inv
          queue_valid := ⟨w, f, hv, ⟨hfit.waiting_fit, hfit.read_fit, fun hc => by cases hc⟩⟩ }
        waiting_valid := hs.reach.waiting_valid
        link_now_le := hs.reach.link_now_le
        host_limit_le := hs.reach.host_limit_le
        port_limit_le := hs.reach.port_limit_le
        extra_link := hs.reach.extra_link }
      ports_len := hs.ports_len, routes_eq := hs.routes_eq }
  unfold router.Router.poll
  obtain ⟨s1, hfr, hs1⟩ :=
    free_read_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hSlots hs0
  have hl1 : s1.is_lent = false := by
    unfold router.Router.free_read at hfr
    dsimp only at hfr
    cases hrb : s.read_by_net with
    | none => rw [hrb] at hfr; dsimp only at hfr; obtain rfl := Library.ok_inj hfr; rfl
    | some _ =>
      rw [hrb] at hfr; dsimp only at hfr
      obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hfr; obtain rfl := Library.ok_inj h1; rfl
  obtain ⟨s2, hadv, hs2⟩ :=
    advance_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots now hs1
  have hl2 : s2.is_lent = s1.is_lent := by
    have hdcLoop : ∀ next self steps,
        Counted.OkThen (router.Router.drop_changed_loop portRoom routeRoom slotRoom rule (recording driver) next self steps)
          (fun after => after.is_lent = self.is_lent) := by
      apply router.Router.drop_changed_loop.fixpoint_induct
        (motive := fun f => ∀ next self steps, Counted.OkThen (f next self steps) (fun after => after.is_lent = self.is_lent))
      · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
        apply Counted.okThen_func_admissible
      · intro _ ih next self steps
        rw [Counted.okThen_iff]; intro after hd
        cases next with
        | none => dsimp only at hd; obtain rfl := Library.ok_inj hd; rfl
        | some place =>
          dsimp only at hd
          obtain ⟨i, _, d1⟩ := Library.bind_ok_inv hd
          by_cases hlt : steps < i
          · rw [ite_eq_left hlt] at d1
            obtain ⟨_, _, d2⟩ := Library.bind_ok_inv d1
            obtain ⟨b, _, d3⟩ := Library.bind_ok_inv d2
            obtain ⟨⟨self1, next1⟩, hbr, d4⟩ := Library.bind_ok_inv d3
            simp only [Std.uncurry_apply_pair] at d4
            obtain ⟨steps1, _, d5⟩ := Library.bind_ok_inv d4
            have hstep : self1.is_lent = self.is_lent := by
              cases b with
              | true =>
                simp only [↓reduceIte] at hbr
                obtain ⟨_, _, b1⟩ := Library.bind_ok_inv hbr
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj b1); rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                obtain ⟨⟨_, s2'⟩, hdf, b1⟩ := Library.bind_ok_inv hbr
                simp only [Std.uncurry_apply_pair] at b1
                obtain ⟨hEqS, _⟩ := Prod.mk.inj (Library.ok_inj b1)
                rw [← hEqS]
                unfold router.Router.drop_for router.Router.drop_packet at hdf
                obtain ⟨_, _, f1⟩ := Library.bind_ok_inv hdf; obtain ⟨_, _, f2⟩ := Library.bind_ok_inv f1
                obtain ⟨_, _, f3⟩ := Library.bind_ok_inv f2; obtain ⟨_, _, f4⟩ := Library.bind_ok_inv f3
                obtain ⟨⟨_, _⟩, _, f5⟩ := Library.bind_ok_inv f4; obtain ⟨_, _, f6⟩ := Library.bind_ok_inv f5
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj f6); rfl
            exact ((Counted.okThen_iff _ _).mp (ih next1 self1 steps1) after d5).trans hstep
          · rw [ite_eq_right hlt] at d1; obtain rfl := Library.ok_inj d1; rfl
    unfold router.Router.advance at hadv
    obtain ⟨⟨b, _⟩, _, a1⟩ := Library.bind_ok_inv hadv
    simp only [Std.uncurry_apply_pair] at a1
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at a1; obtain rfl := Library.ok_inj a1; rfl
    | true =>
      simp only [↓reduceIte] at a1
      obtain ⟨t1, _, a2⟩ := Library.bind_ok_inv a1
      unfold router.Router.drop_changed at a2
      obtain ⟨fst, _, a3⟩ := Library.bind_ok_inv a2
      exact (Counted.okThen_iff _ _).mp (hdcLoop fst { s1 with table := t1 } 0#usize) s2 a3
  have hl2' : s2.is_lent = false := hl2.trans hl1
  obtain ⟨sp, hsp, _, _, _⟩ := Room.all_spec hPorts s2.table.ports
  obtain ⟨s3, hl0, hs3, hl3⟩ :=
    Effect.Router.poll_loop0_ok portRoom routeRoom slotRoom rule (recording driver)
      (Inv := fun x => PollInv portsIn slotsIn slots numPorts routes x ∧ x.is_lent = false)
      (fun x p hx => by
        obtain ⟨x1, hrt, hx1, hlx1⟩ :=
          run_timers_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
            hPorts hRoutes hSlots hRep hWork hPlaces p hx.1 hx.2
        exact ⟨x1, hrt, hx1, hlx1⟩)
      s2 (Slice.len sp) 0#usize ⟨hs2, hl2'⟩
  obtain ⟨s4, hl1', hs4, hl4⟩ :=
    Effect.Router.poll_loop1_ok portRoom routeRoom slotRoom rule (recording driver)
      (Inv := fun x => PollInv portsIn slotsIn slots numPorts routes x ∧ x.is_lent = false)
      (fun x p hx => by
        obtain ⟨x1, hta, hx1, hlx1⟩ :=
          take_all_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
            hPorts hRoutes hSlots hRep hWork hPlaces p hx.1 hx.2
        exact ⟨x1, hta, hx1, hlx1⟩)
      s3 (Slice.len sp) 0#usize ⟨hs3, hl3⟩
  obtain ⟨s5, hl2'', hs5, _⟩ :=
    Effect.Router.poll_loop2_ok portRoom routeRoom slotRoom rule (recording driver)
      (Inv := fun x => PollInv portsIn slotsIn slots numPorts routes x ∧ x.is_lent = false)
      (fun x p hx => by
        obtain ⟨x1, hsv, hx1, hlx1⟩ :=
          serve_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
            hPorts hSlots hWork hPlaces p hx.1 hx.2
        exact ⟨x1, hsv, hx1, hlx1⟩)
      s4 (Slice.len sp) 0#usize ⟨hs4, hl4⟩
  exact ⟨s5, by simp [hfr, hadv, hsp, hl0, hl1', hl2''], hs5⟩

theorem send_total_and_inv {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R}
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ after, router.Router.Insts.Fictionet_stackDeviceDevice.send
        portRoom routeRoom slotRoom rule (recording driver) s = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.send
  cases hlent : s.is_lent with
  | false => exact ⟨s, rfl, hs⟩
  | true =>
    obtain ⟨w0, f0, hv0, hfit0⟩ := hs.reach.base.queue_valid
    obtain ⟨qback, hqmut, hback2⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv0
    set sl := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt
    have hlen_sl : sl.len.val ≤ MTU.val := hfit0.lent_fit hlent hv0.at_hand_lt
    obtain ⟨octs, hocts, _, hoctsLen⟩ := Effect.Memory.slot_octets_ok sl hlen_sl
    obtain ⟨o, hread, hreadSpec⟩ := header_read_total octs
    simp only [hqmut, hocts, hread, Std.bind_ok, Std.uncurry_apply_pair]
    have hclear : ∀ (v : memory.Slot MTU),
        queue.Queue.impl.at_hand slotRoom (qback v) = ok v ∧
        PollInv portsIn slotsIn slots numPorts routes { s with queue := qback v, is_lent := false } := by
      intro v
      obtain ⟨hslots2, hv2⟩ := hback2 v
      obtain ⟨back3, hmut3, hback3⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
      have hbkEq : qback = back3 := (Library.ok_pair_inj (hqmut.symm.trans hmut3)).2
      have hah2 : (qback v).at_hand = s.queue.at_hand := by rw [hbkEq]; exact (hback3 v).2.2.2.2
      have hlen2 : (slotsIn (qback v).slots).length = (slotsIn s.queue.slots).length := by
        rw [hslots2, List.length_set]
      have hne_wait : ∀ i ∈ w0, s.queue.at_hand.val ≠ i := fun i hi eq => hv0.at_hand_not_wait (eq ▸ hi)
      have hne_read : ∀ r, s.read_by_net = some r → s.queue.at_hand.val ≠ r.val := fun r hr eq =>
        hv0.read_ne_at_hand r hr eq.symm
      have hget_ne : ∀ (j : Nat) (hj : j < (slotsIn (qback v).slots).length),
          s.queue.at_hand.val ≠ j →
          (slotsIn (qback v).slots)[j]'hj = (slotsIn s.queue.slots)[j]'(by omega) := fun j hj hne => by
        simp only [hslots2]; exact List.getElem_set_ne hne (by simpa only [hslots2] using hj)
      have hfit2 : LiveSlotsFit slotsIn (qback v) false s.read_by_net w0 :=
        { waiting_fit := fun i hi hj => by rw [hget_ne i hj (hne_wait i hi)]; exact hfit0.waiting_fit i hi (by omega)
          read_fit := fun r hr hj => by rw [hget_ne r.val hj (hne_read r hr)]; exact hfit0.read_fit r hr (by omega)
          lent_fit := fun hc => by cases hc }
      have hwv2 : ∀ i ∈ w0, ∀ (h : i < (slotsIn (qback v).slots).length),
          WaitingSlotValid ((slotsIn (qback v).slots)[i]'h) := fun i hi hj => by
        rw [hget_ne i hj (hne_wait i hi)]
        exact hs.reach.waiting_valid w0 f0 hv0 i hi (by omega)
      refine ⟨?_, {
        reach := {
          base := { slots_len := hlen2.trans hs.reach.base.slots_len, ports_inv := hs.reach.base.ports_inv,
                    queue_valid := ⟨w0, f0, hv2, hfit2⟩ }
          waiting_valid := fun w' f' hv' => poll_chain_det hv'.wait_chain hv2.wait_chain ▸ hwv2
          link_now_le := hs.reach.link_now_le, host_limit_le := hs.reach.host_limit_le
          port_limit_le := hs.reach.port_limit_le, extra_link := hs.reach.extra_link }
        ports_len := hs.ports_len, routes_eq := hs.routes_eq }⟩
      rw [Queue.at_hand_spec hSlots (qback v) hv2.at_hand_lt]
      congr 1; simp only [hslots2, hah2]
      exact List.getElem_set_self (by rw [List.length_set]; exact hv0.at_hand_lt)
    cases o with
    | none =>
      exact ⟨{ s with queue := qback sl, is_lent := false }, rfl, (hclear sl).2⟩
    | some seen =>
      obtain ⟨hval, hle, _, _, _, _⟩ := hreadSpec seen rfl
      have hseenMtu : (Slice.len seen.octets).val ≤ MTU.val := by rw [Slice.len_val]; omega
      have hseenMax : (Slice.len seen.octets).val ≤ 65575 := by
        rw [Slice.len_val]; exact Effect.Header.validSeen_len_le hval
      obtain ⟨s2, rback, hroom, hs2Len, hrback⟩ := Effect.Memory.slot_room_ok sl (Slice.len seen.octets) hseenMtu
      obtain ⟨_, hrlen, _, _, _, _, _⟩ := hrback s2 hs2Len
      obtain ⟨hathand1, hs1⟩ := hclear (rback s2)
      have hfit1 : AtHandFit slotRoom { s with queue := qback (rback s2), is_lent := false } :=
        ⟨rfl, fun sl' hsl' => by
          obtain rfl := Library.ok_inj (hathand1.symm.trans hsl')
          rw [hrlen]; exact ⟨hseenMtu, hseenMax⟩⟩
      obtain ⟨after, hp, hsA, _⟩ :=
        pass_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hRep hWork hPlaces false hs1 hfit1
      exact ⟨after, by simp [hroom, hp], hsA⟩

/-! ## 3. Full `UncountedTotality` and `poll` / `send` `PollReachInv` preservation -/

private theorem waiting_total_poll (sl : Slice (Port (Recorded D))) (p : Usize) :
    ∃ n : Usize, interface.waiting sl p = ok n := by
  obtain ⟨n, hn, _⟩ := Effect.Interface.waiting_ok sl p; exact ⟨n, hn⟩

/-- Full `Top.UncountedTotality` over `PollReachInv`. -/
theorem uncountedTotality_pollReachInv
    {KportNew Kset : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver)
    (hSimple : SimplePlacesContract driver KportNew Kset)
    (hPlaces : PollPlacesContract) :
    UncountedTotality driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      (PollReachInv portsIn slotsIn slots) where
  portNew := hSimple.port_new_ok
  routerNew := fun held listed program _ _ _ => by
    obtain ⟨sR, hR, _⟩ := hRoutes.all listed
    obtain ⟨sP, hP, _⟩ := hPorts.all held
    obtain ⟨sS, hS, hSval⟩ := hSlots.all slots
    exact Effect.Router.new_ok portRoom routeRoom slotRoom rule (recording driver)
      held listed program slots hR hP hS
      (Table.are_sound_ok sR (Slice.len sP) Effect.Kinds.same_family_ok
        Effect.Kinds.is_unicast_ok Effect.Kinds.is_group_ok)
      (fun t => by obtain ⟨t', ht', _⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes t; exact ⟨t', ht'⟩)
      (fun t => by obtain ⟨f, hf⟩ := Table.find_expiry_spec portRoom hRoutes t; exact ⟨_, hf⟩)
      (fun h2 => by obtain ⟨q, _, hq, _, _⟩ := Queue.new_spec hSlots slots (by simpa [Slice.length, hSval] using h2); exact ⟨q, hq⟩)
  setPort := fun s p port hs => by
    unfold router.Router.set_port
    obtain ⟨sl, hsl, _, hslLen, _⟩ := Room.all_spec hPorts s.table.ports
    rw [hsl, Std.bind_ok]
    by_cases hge : p >= Slice.len sl
    · rw [ite_eq_left hge]; exact ⟨.Err .NoPort, s, rfl⟩
    · rw [ite_eq_right hge, Effect.Router.fits_ok, Std.bind_ok]
      have hsetOk : ∃ s2,
          (do
            let self1 ← router.Router.empty portRoom routeRoom slotRoom rule (recording driver) s p
            let (s1, all_mut_back) ← portRoom.all_mut self1.table.ports
            let (p0, index_mut_back) ← Slice.index_mut_usize s1 p
            let s2 := index_mut_back p0
            let s3 ← Slice.update s2 p port
            let t := all_mut_back s3
            let self2 ← router.Router.drop_changed portRoom routeRoom slotRoom rule (recording driver)
              { self1 with table := { self1.table with ports := t } }
            ok ((core.result.Result.Ok () : core.result.Result Unit fictionet_router.Error), self2)) =
          ok ((core.result.Result.Ok () : core.result.Result Unit fictionet_router.Error), s2) := by
        have hlt : p.val < (portsIn s.table.ports).length := by
          have : ¬ p.val ≥ (Slice.len sl).val := hge; rw [Slice.len_val, hslLen] at this; omega
        obtain ⟨s1, hemp, hs1⟩ := empty_qinv driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hSlots p (qStateInv_of_base portsIn routesIn slotsIn slots hs.base)
        obtain ⟨s1sl, back, hmut, _, hs1len, _, hback⟩ := Room.change_spec hPorts s1.table.ports
        have hlt1 : p.val < s1sl.length := by rw [hs1len, hs1.ports_len]; exact hlt
        obtain ⟨⟨oldP, idxBack⟩, hidx, _, hb⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec s1sl p hlt1)
        have hlen2 : p.val < (idxBack oldP).length := by rw [hb]; simp [Slice.length, Slice.set_val_eq, List.length_set, hlt1]
        obtain ⟨s3, hupd, hs3eq⟩ := Library.ok_of_spec (Slice.update_spec (idxBack oldP) p port hlen2)
        have hs3len : s3.length = s1sl.length := by rw [hs3eq, hb]; simp [Slice.length, Slice.set_val_eq, List.length_set]
        have hplen3 : (portsIn (back s3)).length = (portsIn s.table.ports).length := by
          rw [hback s3 hs3len, ← Slice.length, hs3len, hs1len, hs1.ports_len]
        obtain ⟨s2, hdc, _⟩ := drop_changed_qinv driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hRoutes hSlots
          (s := { s1 with table := { s1.table with ports := back s3 } })
          ⟨hplen3, hs1.routes_len, hs1.slots_len, hs1.queue_valid⟩
        exact ⟨s2, by simp [hemp, hmut, hidx, hupd, hdc]⟩
      cases port.used with
      | none =>
        dsimp only; rw [ite_eq_left rfl]
        obtain ⟨s2, hs2⟩ := hsetOk; exact ⟨.Ok (), s2, hs2⟩
      | some used =>
        dsimp only
        by_cases hmtu : used.device_mtu <= MTU
        · rw [ite_eq_left (decide_eq_true hmtu)]
          obtain ⟨s2, hs2⟩ := hsetOk; exact ⟨.Ok (), s2, hs2⟩
        · rw [ite_eq_right (by rw [decide_eq_false hmtu]; decide)]
          exact ⟨.Err .Slots, s, rfl⟩
  setIpAddrs := fun s p addrs hs => by
    unfold router.Router.set_ip_addrs
    obtain ⟨now, hnow, _⟩ := Table.now_ms_spec portRoom routeRoom s.table
    obtain ⟨sl, all_back, cur, at_back, _, hslVal, hat_ok, hpm, hpm_back⟩ :=
      Table.port_mut_spec hPorts routeRoom s.table p (fun sl' => at_mut_len_ok sl' p)
    simp only [hnow, hpm, Std.bind_ok]
    cases hcur : cur with
    | none => exact ⟨.Err .NoPort, { s with table := { s.table with ports := all_back (at_back none) } }, by simp⟩
    | some used =>
      obtain ⟨c1, _, hok1, hc1, _⟩ := Effect.Interface.at_mut_ok sl p
      have hcur_eq : cur = ((portsIn s.table.ports)[p.val]?).bind (·.used) := by
        rw [(Library.ok_pair_inj (hat_ok.symm.trans hok1)).1, hc1, hslVal]
      have hlink : PlacesLinkInv used.link := by
        rw [hcur] at hcur_eq
        cases hg : (portsIn s.table.ports)[p.val]? with
        | none => rw [hg] at hcur_eq; cases hcur_eq
        | some prt => rw [hg, Option.bind_some] at hcur_eq; exact (hs.base.ports_inv prt (List.mem_of_getElem? hg) used hcur_eq.symm).2
      obtain ⟨b, used1, hset⟩ := hSimple.set_ip_addrs_ok used now addrs hlink
      cases b with
      | false =>
        exact ⟨.Err .Address, { s with table := { s.table with ports := all_back (at_back (some used1)) } }, by simp [hset]⟩
      | true =>
        obtain ⟨s1, hdc, _⟩ := drop_changed_qinv driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hRoutes hSlots
          (s := { s with table := { s.table with ports := all_back (at_back (some used1)) } })
          ⟨(hpm_back (some used1)).2, rfl, hs.base.slots_len, hs.base.queue_valid⟩
        exact ⟨.Ok (), s1, by simp [hset, hdc]⟩
  setRoutes := fun s listed hs => by
    obtain ⟨sR, hR, _⟩ := hRoutes.all listed
    obtain ⟨sP, hP, _⟩ := hPorts.all s.table.ports
    refine Effect.Router.set_routes_ok portRoom routeRoom slotRoom rule (recording driver) s listed hR hP
      (Table.are_sound_ok sR (Slice.len sP) Effect.Kinds.same_family_ok Effect.Kinds.is_unicast_ok Effect.Kinds.is_group_ok)
      (by obtain ⟨t', ht', _⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes { s.table with routes := listed }; exact ⟨t', ht'⟩)
      (fun t => by obtain ⟨f, hf⟩ := Table.find_expiry_spec portRoom hRoutes t; exact ⟨_, hf⟩)
      (fun t => by
        obtain ⟨s1, hdc, _⟩ := drop_changed_qinv driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hRoutes hSlots (s := { s with table := t })
          ⟨rfl, rfl, hs.base.slots_len, hs.base.queue_valid⟩
        exact ⟨s1, hdc⟩)
  setRule := fun s program hs => by
    obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
    have hq := qStateInv_of_base portsIn routesIn slotsIn slots hs.base
    obtain ⟨after, hok, _⟩ := Effect.Router.set_rule_ok portRoom routeRoom slotRoom rule (recording driver)
      (queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule hPorts hSlots hlen0)
      s program hq ⟨hq.ports_len, hq.routes_len, hq.slots_len, hq.queue_valid⟩ (fun _ h => h)
    exact ⟨after, hok⟩
  deviceMut := fun s p _ => by
    obtain ⟨_, _, _, _, _, _, _, hpm, _⟩ := Table.port_mut_spec hPorts routeRoom s.table p (fun sl' => at_mut_len_ok sl' p)
    obtain ⟨rback, hdm, _⟩ := Effect.Router.device_mut_ok portRoom routeRoom slotRoom rule (recording driver) s p hpm
    exact ⟨_, rback, hdm⟩
  poll := fun s now hs => by
    obtain ⟨after, hp, _⟩ := poll_total_and_inv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces now (PollInv.mk hs rfl rfl)
    exact ⟨after, hp⟩
  receive := fun s now hs => by
    unfold router.Router.Insts.Fictionet_stackDeviceDevice.receive
    have h0 : QStateInv portsIn routesIn slotsIn (portsIn s.table.ports).length (routesIn s.table.routes).length
        (slotsIn slots).length { s with table := { s.table with has_net := true } } :=
      ⟨rfl, rfl, hs.base.slots_len, hs.base.queue_valid⟩
    obtain ⟨s1, hfr, hs1⟩ := free_read_qinv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule hSlots h0
    obtain ⟨s2, hadv, hs2⟩ := advance_qinv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots now hs1
    obtain ⟨sl0, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
    have hc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      (numPorts := (portsIn s.table.ports).length) (numRoutes := (routesIn s.table.routes).length) hPorts hSlots hlen0
    obtain ⟨o, hfh, hfh_post⟩ := Effect.Host.first_for_host_ok portRoom routeRoom slotRoom rule (recording driver) s2
      (ValidPlace slotsIn s2) (Slice.len sl0)
      ⟨hc.len s2 hs2, fun pl hpl => hc.slot s2 pl hs2 hpl, fun pl hpl => hc.after s2 pl hs2 hpl⟩ (hc.first s2 hs2)
    simp only [hfr, hadv, hfh, Std.bind_ok]
    cases o with
    | none => exact ⟨none, s2, rfl⟩
    | some place =>
      obtain ⟨⟨w2, _, _, hv2', hpin2⟩, _, _, _⟩ := hfh_post place rfl
      obtain ⟨waiting, _, hv2, hfit2⟩ := hs2.queue_valid
      have hat_mem : place.at.val ∈ waiting := poll_chain_det hv2'.wait_chain hv2.wait_chain ▸ poll_placeIn_at_mem hpin2
      have hat_lt := Queue.chain_lt hv2.wait_chain _ hat_mem
      have hsl := Queue.slot_spec hSlots s2.queue place.at hat_lt
      obtain ⟨t, hgoes, _⟩ := Table.one_goes_spec hPorts routeRoom s2.table
        ((slotsIn s2.queue.slots)[place.at.val]'hat_lt).origin (waiting_total_poll (D := D)) (at_mut_len_ok (D := D))
      obtain ⟨_, q, hrem, _, _, _, _, hlt_bef, hge_bef⟩ := Queue.remove_spec hSlots s2.queue place hat_lt
      have hlen_q : (slotsIn q.slots).length = (slotsIn s2.queue.slots).length := by
        by_cases hb : place.before.val < (slotsIn s2.queue.slots).length
        · rw [(hlt_bef hb).2, List.length_set]
        · rw [(hge_bef (by omega)).2]
      have hat_lt_q : place.at.val < (slotsIn q.slots).length := by omega
      have hsl1 := Queue.slot_spec hSlots q place.at hat_lt_q
      have hfit_len : ((slotsIn q.slots)[place.at.val]'hat_lt_q).len.val ≤ MTU.val := by
        have horig := hfit2.waiting_fit place.at.val hat_mem hat_lt
        by_cases hb : place.before.val < (slotsIn s2.queue.slots).length
        · have hslq := (hlt_bef hb).2
          by_cases heq : place.before.val = place.at.val
          · have hget : (slotsIn q.slots)[place.at.val]'hat_lt_q =
                { (slotsIn s2.queue.slots)[place.before.val]'hb with next := ((slotsIn s2.queue.slots)[place.at.val]'hat_lt).next } := by
              simp only [hslq, ← heq]; exact List.getElem_set_self (by rw [List.length_set]; exact hb)
            rw [hget]; simpa only [heq] using horig
          · have hget : (slotsIn q.slots)[place.at.val]'hat_lt_q = (slotsIn s2.queue.slots)[place.at.val]'hat_lt := by
              simp only [hslq]; exact List.getElem_set_ne heq (by simpa only [hslq] using hat_lt_q)
            rw [hget]; exact horig
        · simpa only [(hge_bef (by omega)).2] using horig
      obtain ⟨octs, hocts, _, _⟩ := Effect.Memory.slot_octets_ok _ hfit_len
      exact ⟨some octs, { s2 with table := t, queue := q, read_by_net := some place.at },
        by simp [hsl, hgoes, hrem, hsl1, hocts]⟩
  release := fun s hs => by
    obtain ⟨_, _, hv, _⟩ := hs.base.queue_valid
    obtain ⟨_, hrel⟩ := Effect.Router.release_ok portRoom routeRoom slotRoom rule (recording driver) s
      (fun at_ hat => by obtain ⟨q', hgb, _⟩ := Queue.give_back_spec hSlots s.queue at_ (hv.read_lt at_ hat); exact ⟨q', hgb⟩)
    exact ⟨_, hrel⟩
  transmit := fun s now packet hs => by
    unfold router.Router.Insts.Fictionet_stackDeviceDevice.transmit
    obtain ⟨s1, hadv, hs1⟩ := advance_qinv driver portRoom routeRoom slotRoom portsIn routesIn
      slotsIn slots rule hPorts hRoutes hSlots now (qStateInv_of_base portsIn routesIn slotsIn slots hs.base)
    rw [hadv, Std.bind_ok, Queue.has_free_spec hSlots s1.queue, Std.bind_ok]
    have hgoTrue : ∀ (hle : packet.len.val ≤ MTU.val),
        ∃ sl0 qback sl1 rback,
          queue.Queue.at_hand_mut slotRoom s1.queue = ok (sl0, qback) ∧
          memory.Slot.room { sl0 with origin := rules.Origin.Host, time := s1.table.now, is_silent := false }
            packet.len = ok (sl1, rback) := fun hle => by
      obtain ⟨_, _, hv1, _⟩ := hs1.queue_valid
      obtain ⟨qback, hmut, _⟩ := Queue.at_hand_mut_spec hSlots s1.queue hv1.at_hand_lt
      obtain ⟨sl1, rback, hroom, _, _⟩ := Effect.Memory.slot_room_ok _ packet.len hle
      exact ⟨_, qback, sl1, rback, hmut, hroom⟩
    by_cases hfree : s1.queue.free.val < (slotsIn s1.queue.slots).length
    · rw [ite_eq_left (decide_eq_true hfree), Std.bind_ok]
      by_cases hle : packet.len <= MTU
      · rw [ite_eq_left (by simp only [Bool.true_and, decide_eq_true_eq]; exact hle)]
        obtain ⟨_, _, sl1, _, hmut, hroom⟩ := hgoTrue hle
        simp only [hmut, Effect.Memory.slot_begin_ok, hroom, Std.bind_ok, Std.uncurry_apply_pair]
        exact ⟨some sl1, _, rfl⟩
      · rw [ite_eq_right (by simp only [Bool.true_and, decide_eq_true_eq]; exact hle)]
        exact ⟨none, _, rfl⟩
    · rw [ite_eq_right (by rw [decide_eq_false hfree]; decide)]
      obtain ⟨o, ho⟩ := Table.busiest_ok hPorts routeRoom s1.table rules.Origin.Host (waiting_total_poll (D := D))
      rw [ho, Std.bind_ok]
      cases o with
      | Host =>
        dsimp only; rw [Std.bind_ok]
        rw [ite_eq_right (by simp)]
        exact ⟨none, _, rfl⟩
      | Port _ =>
        dsimp only; rw [Std.bind_ok]
        by_cases hle : packet.len <= MTU
        · rw [ite_eq_left (by simp only [Bool.true_and, decide_eq_true_eq]; exact hle)]
          obtain ⟨_, _, sl1, _, hmut, hroom⟩ := hgoTrue hle
          simp only [hmut, Effect.Memory.slot_begin_ok, hroom, Std.bind_ok, Std.uncurry_apply_pair]
          exact ⟨some sl1, _, rfl⟩
        · rw [ite_eq_right (by simp only [Bool.true_and, decide_eq_true_eq]; exact hle)]
          exact ⟨none, _, rfl⟩
  send := fun s hs => by
    obtain ⟨after, hsd, _⟩ := send_total_and_inv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces (PollInv.mk hs rfl rfl)
    exact ⟨after, hsd⟩
  counts := fun s p _ => by
    obtain ⟨_, _, _, hport⟩ := Table.port_spec hPorts routeRoom s.table p
    rw [Effect.Interface.at_ok] at hport
    exact ⟨_, Effect.Router.counts_ok portRoom routeRoom slotRoom rule (recording driver) s p hport⟩
  addresses := fun s _ => by
    obtain ⟨sl, hsl, _⟩ := hPorts.all s.table.ports
    exact Effect.Host.addresses_ok portRoom routeRoom slotRoom rule (recording driver) s
      (by
        obtain ⟨o, ho⟩ := Table.default_port_ok hPorts hRoutes s.table
          (fun p r to_ => Table.leads_ok hPorts routeRoom s.table p r to_
            Effect.Kinds.same_family_ok (fun s' q => ⟨_, Effect.Interface.at_ok s' q⟩))
          (fun s' q => ⟨_, Effect.Interface.at_ok s' q⟩)
        exact ⟨o, ho, fun u _ => used_own_ok u⟩)
      ⟨sl, hsl, fun _ _ u _ => used_own_ok u⟩
  pollAt := fun s now _ => by
    obtain ⟨sl, hsl, _⟩ := hPorts.all s.table.ports
    exact Effect.Router.poll_at_ok portRoom routeRoom slotRoom rule (recording driver) s now
      ⟨sl, hsl, fun _ _ u _ => by obtain ⟨w, hw, _⟩ := Effect.Interface.next_poll_ok u; exact ⟨w, hw⟩⟩

theorem stepPreserves_poll_pollReachInv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s after : router.Router Ports Routes Slots R} {now : Instant} {steps : Nat}
    (hs : PollReachInv portsIn slotsIn slots s)
    (hcalled : (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run =
      ok (after, steps)) :
    PollReachInv portsIn slotsIn slots after ∧
    (portsIn after.table.ports).length = (portsIn s.table.ports).length ∧
    after.table.routes = s.table.routes := by
  have hnat : router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after :=
    (Counted.router.Router.poll.erase portRoom routeRoom slotRoom rule (recording driver) s now after).mpr ⟨steps, hcalled⟩
  obtain ⟨after', hp', hinv'⟩ :=
    poll_total_and_inv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces now
      (PollInv.mk hs rfl rfl)
  obtain rfl := Library.ok_inj (hnat.symm.trans hp')
  exact ⟨hinv'.reach, hinv'.ports_len, hinv'.routes_eq⟩

theorem stepPreserves_send_pollReachInv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s after : router.Router Ports Routes Slots R} {steps : Nat}
    (hs : PollReachInv portsIn slotsIn slots s)
    (hcalled : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule · s) after steps) :
    PollReachInv portsIn slotsIn slots after ∧
    (portsIn after.table.ports).length = (portsIn s.table.ports).length ∧
    after.table.routes = s.table.routes := by
  have hnat : router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule (recording driver) s = ok after :=
    (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send.erase
      portRoom routeRoom slotRoom rule (recording driver) s after).mpr ⟨steps, hcalled (recording driver)⟩
  obtain ⟨after', hs', hinv'⟩ :=
    send_total_and_inv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces
      (PollInv.mk hs rfl rfl)
  obtain rfl := Library.ok_inj (hnat.symm.trans hs')
  exact ⟨hinv'.reach, hinv'.ports_len, hinv'.routes_eq⟩

end PollTop

end RouterProofs.Top
