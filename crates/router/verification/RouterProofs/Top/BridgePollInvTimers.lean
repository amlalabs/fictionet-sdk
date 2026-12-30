import RouterProofs.Top.BridgePollLinks

/-! # `PollInv` totality for `fail`, `end_waits`, and `run_timers`

Proves `PollInv`-preserving totality for `fail`, `end_waits`, and
`run_timers`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

section PollTimers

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

/-! ## 2. `PollInv` totality for `fail`, `end_waits`, and `run_timers` -/

theorem fail_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (place : queue.Place) (wasAsked : Bool)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false)
    (hvp : ValidPlace slotsIn s place) :
    ∃ next after, router.Router.fail portRoom routeRoom slotRoom rule (recording driver) s place wasAsked =
      ok (next, after) ∧ PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false ∧
      ∀ p, next = some p → ValidPlace slotsIn after p := by
  obtain ⟨w0, f0, w0', hv0, hpin0⟩ := hvp
  obtain ⟨w1, _, hv1, hfit1⟩ := hs.reach.base.queue_valid
  have hwEq : w0 = w1 := poll_chain_det hv0.wait_chain hv1.wait_chain
  subst hwEq
  have hat_mem := poll_placeIn_at_mem hpin0
  have hat_lt := Queue.chain_lt hv0.wait_chain _ hat_mem
  have hslot := Queue.slot_spec hSlots s.queue place.at hat_lt
  have hlen_sl := hfit1.waiting_fit place.at.val hat_mem hat_lt
  obtain ⟨octs, hocts, _, _⟩ := Effect.Memory.slot_octets_ok _ hlen_sl
  obtain ⟨o, hread, hreadSpec⟩ := header_read_total octs
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
    (numPorts := numPorts) (routes := routes) hPorts hSlots hlen0
  unfold router.Router.fail
  rw [hslot, Std.bind_ok, hocts, Std.bind_ok, hread, Std.bind_ok]
  set sl := (slotsIn s.queue.slots)[place.at.val]'hat_lt
  have htail : ∀ (t1 : table.Table Ports Routes) (out : Array U8 1280#usize) (told : Option Usize),
      PollInv portsIn slotsIn slots numPorts routes { s with table := t1 } →
      ValidPlace slotsIn { s with table := t1 } place →
      (∀ len, told = some len → len.val ≤ 1280 ∧ len.val ≤ MTU.val) →
      ∃ next s2,
        router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver)
          { s with table := t1 } place table.End.NoAnswer = ok (next, s2) ∧
        PollInv portsIn slotsIn slots numPorts routes s2 ∧ s2.is_lent = false ∧
        (∀ p, next = some p → ValidPlace slotsIn s2 p) ∧
        (∀ len, told = some len → ∃ octs' s3,
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := len } = ok octs' ∧
          router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver)
            s2 sl.origin octs' false = ok s3 ∧
          PollInv portsIn slotsIn slots numPorts routes s3 ∧ s3.is_lent = false ∧
          ∀ p, next = some p → ValidPlace slotsIn s3 p) := by
    intro t1 out told hs1 hvp1 hbound
    obtain ⟨next, s2, hdf, hs2, hvp2⟩ := hqc.drop_for { s with table := t1 } place .NoAnswer hs1 hvp1
    have hlent2 : s2.is_lent = false := by
      unfold router.Router.drop_for router.Router.drop_packet at hdf
      obtain ⟨_, _, d1⟩ := Library.bind_ok_inv hdf; obtain ⟨_, _, d2⟩ := Library.bind_ok_inv d1
      obtain ⟨_, _, d3⟩ := Library.bind_ok_inv d2; obtain ⟨_, _, d4⟩ := Library.bind_ok_inv d3
      obtain ⟨⟨_, _⟩, _, d5⟩ := Library.bind_ok_inv d4; obtain ⟨_, _, d6⟩ := Library.bind_ok_inv d5
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj d6); exact hlent
    have hfree2 : s2.queue.free.val < (slotsIn s2.queue.slots).length := by
      unfold router.Router.drop_for router.Router.drop_packet at hdf
      obtain ⟨_, _, d1⟩ := Library.bind_ok_inv hdf; obtain ⟨_, _, d2⟩ := Library.bind_ok_inv d1
      obtain ⟨_, _, d3⟩ := Library.bind_ok_inv d2; obtain ⟨_, _, d4⟩ := Library.bind_ok_inv d3
      obtain ⟨⟨_, q1⟩, hrem, d5⟩ := Library.bind_ok_inv d4; obtain ⟨q2, hgb, d6⟩ := Library.bind_ok_inv d5
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj d6)
      have hlen1 : (slotsIn q1.slots).length = (slotsIn s.queue.slots).length := by
        obtain ⟨_, q1', hrem', _, _, _, _, hltB, hgeB⟩ := Queue.remove_spec hSlots s.queue place hat_lt
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hrem.symm.trans hrem')
        by_cases hbef : place.before.val < (slotsIn s.queue.slots).length
        · rw [(hltB hbef).2, List.length_set]
        · rw [(hgeB (by omega)).2]
      obtain ⟨q2', hgb', hslots2', _, _, hfree2', _⟩ := Queue.give_back_spec hSlots q1 place.at (by omega)
      obtain rfl := Library.ok_inj (hgb.symm.trans hgb')
      rw [hfree2', hslots2', List.length_set, hlen1]; exact hat_lt
    refine ⟨next, s2, hdf, hs2, hlent2, hvp2, fun len hlenEq => ?_⟩
    obtain ⟨h1280, hmtu⟩ := hbound len hlenEq
    have hl : len.val ≤ out.to_slice.length := by
      simp only [Slice.length, Array.val_to_slice, out.property]; scalar_tac
    obtain ⟨octs', hidx, hocts'Len⟩ : ∃ octs' : Slice U8,
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := len } = ok octs' ∧
        octs'.length = len.val := by
      simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq, exists_eq_left']
      simp [Slice.length, Array.val_to_slice, List.slice, out.property]
      exact h1280
    obtain ⟨s3, hpm, hs3, hlent3⟩ :=
      pass_made_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces sl.origin octs' false hs2 hlent2
        (by rw [hocts'Len]; exact hmtu) (by omega)
    exact ⟨octs', s3, hidx, hpm, hs3, hlent3, fun p hp =>
      pass_made_false_preserves_place driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hSlots hs2 hfree2 hpm (hvp2 p hp)⟩
  cases o with
  | none =>
    dsimp only; rw [Std.bind_ok]; simp only [Std.uncurry_apply_pair]
    obtain ⟨next, s2, hdf, hs2, hlent2, hvp2, _⟩ :=
      htail s.table message.NOTHING none hs ⟨w0, f0, w0', hv0, hpin0⟩ (fun _ hc => nomatch hc)
    rw [hdf, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
    exact ⟨next, s2, rfl, hs2, hlent2, hvp2⟩
  | some seen =>
    dsimp only
    by_cases hcond : ((wasAsked && (¬ sl.held.is_made)) && (¬ sl.is_silent)) = true
    · rw [ite_eq_left hcond]
      obtain ⟨told1, t1, out1, hrep, hbound, hs1⟩ :=
        table_report_poll_ok portRoom routeRoom portsIn routesIn slotsIn slots hPorts hRoutes
          sl.origin seen .NoAnswer message.NOTHING hs (hreadSpec seen rfl).1
      rw [hrep, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
      rw [Std.bind_ok]; simp only [Std.uncurry_apply_pair]
      obtain ⟨next, s2, hdf, hs2, hlent2, hvp2, hsome⟩ :=
        htail t1 out1 told1 hs1 ⟨w0, f0, w0', hv0, hpin0⟩ hbound
      rw [hdf, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
      cases told1 with
      | none => exact ⟨next, s2, rfl, hs2, hlent2, hvp2⟩
      | some len =>
        obtain ⟨octs', s3, hidx, hpm, hs3, hlent3, hvp3⟩ := hsome len rfl
        exact ⟨next, s3, by simp only [hidx, hpm, Std.bind_ok], hs3, hlent3, hvp3⟩
    · rw [ite_eq_right hcond, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
      obtain ⟨next, s2, hdf, hs2, hlent2, hvp2, _⟩ :=
        htail s.table message.NOTHING none hs ⟨w0, f0, w0', hv0, hpin0⟩ (fun _ hc => nomatch hc)
      rw [hdf, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
      exact ⟨next, s2, rfl, hs2, hlent2, hvp2⟩

theorem end_waits_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (port : Usize) (lost : fictionet_core.addresses.Address)
    (reason : fictionet_interface_packets.UnreachableReason)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false) :
    ∃ after, router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver) s port lost reason = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  obtain ⟨allSl, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqcBase := pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
    (numPorts := numPorts) (routes := routes) hPorts hSlots hlen0
  have hqc : Effect.Router.QueueStepContract portRoom routeRoom slotRoom rule (recording driver)
      (fun x => PollInv portsIn slotsIn slots numPorts routes x ∧ x.is_lent = false)
      (ValidPlace slotsIn) allSl.len :=
    { len := fun x hx => hqcBase.len x hx.1
      first := fun x hx => hqcBase.first x hx.1
      slot := fun x pl hx hvp => hqcBase.slot x pl hx.1 hvp
      after := fun x pl hx hvp => hqcBase.after x pl hx.1 hvp
      drop_for := fun x pl e hx hvp => by
        obtain ⟨nxt, x', hdf, hx', hvp'⟩ := hqcBase.drop_for x pl e hx.1 hvp
        have hl' : x'.is_lent = false := by
          unfold router.Router.drop_for router.Router.drop_packet at hdf
          obtain ⟨_, _, d1⟩ := Library.bind_ok_inv hdf; obtain ⟨_, _, d2⟩ := Library.bind_ok_inv d1
          obtain ⟨_, _, d3⟩ := Library.bind_ok_inv d2; obtain ⟨_, _, d4⟩ := Library.bind_ok_inv d3
          obtain ⟨⟨_, _⟩, _, d5⟩ := Library.bind_ok_inv d4; obtain ⟨_, _, d6⟩ := Library.bind_ok_inv d5
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj d6); exact hx.2
        exact ⟨nxt, x', hdf, ⟨hx', hl'⟩, hvp'⟩ }
  obtain ⟨after, hew, hafter, hlentA⟩ := Effect.Router.end_waits_ok portRoom routeRoom slotRoom rule (recording driver) hqc
    (fun x p a hx => by
      unfold router.Router.may_ask
      obtain ⟨sl, _, hslVal, hport⟩ := Table.port_spec hPorts routeRoom x.table p
      rw [hport, Effect.Interface.at_ok, hslVal, Std.bind_ok]
      cases hu : (portsIn x.table.ports)[p.val]?.bind (·.used) with
      | none => exact ⟨false, rfl⟩
      | some used =>
        have hlink : PlacesLinkInv used.link := by
          cases hg : (portsIn x.table.ports)[p.val]? with
          | none => rw [hg] at hu; cases hu
          | some prt => rw [hg, Option.bind_some] at hu; exact (hx.1.reach.base.ports_inv prt (List.mem_of_getElem? hg) used hu).2
        exact Effect.Interface.used_may_ask_ok used a (hPlaces.nd_assigned_source_ok used.link hlink))
    (fun x p hx => by
      unfold router.Router.no_source6
      obtain ⟨sl, _, hslVal, hport⟩ := Table.port_spec hPorts routeRoom x.table p
      rw [hport, Effect.Interface.at_ok, hslVal, Std.bind_ok]
      cases hu : (portsIn x.table.ports)[p.val]?.bind (·.used) with
      | none => exact ⟨false, rfl⟩
      | some used =>
        have hlink : PlacesLinkInv used.link := by
          cases hg : (portsIn x.table.ports)[p.val]? with
          | none => rw [hg] at hu; cases hu
          | some prt => rw [hg, Option.bind_some] at hu; exact (hx.1.reach.base.ports_inv prt (List.mem_of_getElem? hg) used hu).2
        exact Effect.Interface.used_no_source6_ok used
          (hPlaces.nd_assigned_source_ok used.link hlink)
          (hPlaces.nd_has_tentative_ok used.link hlink))
    (fun hop a => Table.leads_to_ok hop a Effect.Kinds.same_ok)
    (fun x pl wa hx hvp => by
      obtain ⟨nxt, x', hf, hx', hl', hvp'⟩ :=
        fail_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hRep hWork hPlaces pl wa hx.1 hx.2 hvp
      exact ⟨nxt, x', hf, ⟨hx', hl'⟩, hvp'⟩)
    s port lost reason ⟨hs, hlent⟩
  exact ⟨after, hew, hafter, hlentA⟩

private def portUnansweredMeasure (hPlaces : PollPlacesContract) (port : Usize)
    (s : router.Router Ports Routes Slots R) : Nat :=
  match (portsIn s.table.ports)[port.val]? with
  | some ⟨some used⟩ => hPlaces.unansweredMeasure used.link
  | _ => 0

private theorem portUnansweredMeasure_le_of_sameLinks (hPlaces : PollPlacesContract) (port : Usize)
    {s1 s2 : router.Router Ports Routes Slots R}
    (h : SameLinks (portsIn s1.table.ports) (portsIn s2.table.ports)) :
    portUnansweredMeasure portsIn hPlaces port s2 ≤ portUnansweredMeasure portsIn hPlaces port s1 := by
  unfold portUnansweredMeasure
  cases h1 : (portsIn s1.table.ports)[port.val]? with
  | none =>
    have hnone : Effect.Router.ActiveAt (portsIn s2.table.ports) port.val (fun _ => False) :=
      h.2 (fun _ => False) port.val (fun _ _ hp _ => by rw [h1] at hp; cases hp)
    cases h2 : (portsIn s2.table.ports)[port.val]? with
    | none => exact Nat.le_refl 0
    | some p2 =>
      rcases p2 with ⟨_ | u2⟩
      · exact Nat.le_refl 0
      · exact (hnone ⟨some u2⟩ u2 h2 rfl).elim
  | some p1 =>
    rcases p1 with ⟨_ | u1⟩
    · have hnone : Effect.Router.ActiveAt (portsIn s2.table.ports) port.val (fun _ => False) :=
        h.2 (fun _ => False) port.val (fun p _ hp hu => by
          rw [h1] at hp; obtain rfl := Option.some.inj hp; cases hu)
      cases h2 : (portsIn s2.table.ports)[port.val]? with
      | none => exact Nat.le_refl 0
      | some p2 =>
        rcases p2 with ⟨_ | u2⟩
        · exact Nat.le_refl 0
        · exact (hnone ⟨some u2⟩ u2 h2 rfl).elim
    · have hle : Effect.Router.ActiveAt (portsIn s2.table.ports) port.val
          (fun u => hPlaces.unansweredMeasure u.link ≤ hPlaces.unansweredMeasure u1.link) :=
        h.2 (fun l => hPlaces.unansweredMeasure l ≤ hPlaces.unansweredMeasure u1.link) port.val
          (fun p u hp hu => by
            rw [h1] at hp; obtain rfl := Option.some.inj hp
            obtain rfl := Option.some.inj hu; exact Nat.le_refl _)
      cases h2 : (portsIn s2.table.ports)[port.val]? with
      | none => exact Nat.zero_le _
      | some p2 =>
        rcases p2 with ⟨_ | u2⟩
        · exact Nat.zero_le _
        · exact hle ⟨some u2⟩ u2 h2 rfl

theorem run_timers_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false) :
    ∃ after, router.Router.run_timers portRoom routeRoom slotRoom rule (recording driver) s port = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  unfold router.Router.run_timers
  obtain ⟨ms, hms, hmsv⟩ := Table.now_ms_spec portRoom routeRoom s.table
  obtain ⟨o0, back0, hpm0, hnone0, hsome0⟩ :=
    pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
  have hnowBack0 : ∀ next, (back0 next).now = s.table.now := fun next => by
    obtain ⟨sl, _, _, _, _, _, _, hpm', _⟩ := Table.port_mut_spec hPorts routeRoom s.table port (fun sl' => by
      obtain ⟨c, b, hok, hf⟩ := poll_at_mut_frame_ok sl' port; exact ⟨c, b, hok, hf.1⟩)
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hpm0.symm.trans hpm'); rfl
  let InvL (x : router.Router Ports Routes Slots R) : Prop :=
    PollInv portsIn slotsIn slots numPorts routes x ∧ x.is_lent = false ∧ x.table.now = s.table.now
  have hrun : ∀ t0 known6, PollInv portsIn slotsIn slots numPorts routes { s with table := t0 } →
      t0.now = s.table.now →
      ∃ after, router.Router.run_timers_loop portRoom routeRoom slotRoom rule (recording driver)
        ms { s with table := t0 } port known6 = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
    intro t0 known6 hs0 hnow0
    obtain ⟨after, hloop, hafter, hlentA, _⟩ :=
      Effect.Router.run_timers_loop_ok portRoom routeRoom slotRoom rule (recording driver) (Inv := InvL)
        (portUnansweredMeasure portsIn hPlaces port) ms port known6
        (fun x hx => by
          unfold router.Router.unanswered
          obtain ⟨o, back, hpm, hnone, hsome⟩ :=
            pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hx.1
          obtain ⟨sl, all_back, cur, at_back, _, hslVal, hat_ok, hpm2, hpm_back⟩ :=
            Table.port_mut_spec hPorts routeRoom x.table port (fun sl' => by
              obtain ⟨c, b, hok, hf⟩ := poll_at_mut_frame_ok sl' port; exact ⟨c, b, hok, hf.1⟩)
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm2)
          obtain ⟨_, _, hok1, hc1, hrest1⟩ := Effect.Interface.at_mut_ok sl port
          obtain ⟨hcEq, hbEq⟩ := Library.ok_pair_inj (hat_ok.symm.trans hok1)
          have hcurEq : o = ((portsIn x.table.ports)[port.val]?).bind (·.used) := by rw [hcEq, hc1, hslVal]
          rw [hpm, Std.bind_ok]
          simp only [Std.uncurry_apply_pair]
          cases o with
          | none =>
            exact ⟨none, { x with table := { x.table with ports := all_back (at_back none) } },
              rfl, ⟨hnone rfl, hx.2.1, hx.2.2⟩, fun hc => nomatch hc⟩
          | some used =>
            obtain ⟨hmtu, hlink, hextra, hnowL, hlim, hupd⟩ := hsome used rfl
            obtain ⟨o1, used1, hu1, hu1Eq, hlink1, hextra1, hnow1, hdec⟩ :=
              hPlaces.unanswered_ok used ms hlink hextra
            have hnowX : used1.link.now.val ≤ x.table.now.micros.val.toNat / 1000 := by
              rw [hx.2.2, ← hmsv] at hnowL ⊢; omega
            have hmtu1 : used1.device_mtu.val ≤ MTU.val := by rw [hu1Eq]; exact hmtu
            have hlim1 : used1.limit.tokens.val ≤ 10 := by rw [hu1Eq]; exact hlim
            refine ⟨o1, { x with table := { x.table with ports := all_back (at_back (some used1)) } },
              by simp only [hu1, Std.bind_ok, Std.uncurry_apply_pair],
              ⟨hupd used1 hmtu1 hlink1 hextra1 hnowX hlim1, hx.2.1, hx.2.2⟩,
              fun hsome1 => ?_⟩
            have hgetOld : (portsIn x.table.ports)[port.val]? = some ⟨some used⟩ := by
              cases hg : (portsIn x.table.ports)[port.val]? with
              | none => rw [hg] at hcurEq; cases hcurEq
              | some prt =>
                cases prt with
                | mk pu =>
                  rw [hg, Option.bind_some] at hcurEq
                  dsimp only at hcurEq
                  have : pu = some used := hcurEq.symm
                  subst this; rfl
            have hgetNew : (portsIn (all_back (at_back (some used1))))[port.val]? = some ⟨some used1⟩ := by
              rw [(hpm_back (some used1)).1, hbEq, (hrest1 (some used1)).2.1, hslVal, hgetOld]
              rfl
            unfold portUnansweredMeasure
            dsimp only
            rw [hgetOld, hgetNew]
            exact hdec hsome1)
        (fun x hop reason hx => by
          obtain ⟨x2, hew, hx2, hl2⟩ :=
            end_waits_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
              hPorts hRoutes hSlots hRep hWork hPlaces port hop reason hx.1 hx.2.1
          obtain ⟨hnow2, hsl, _⟩ :=
            end_waits_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots hew
          exact ⟨x2, hew, ⟨hx2, hl2, hnow2.trans hx.2.2⟩,
            portUnansweredMeasure_le_of_sameLinks portsIn hPlaces port hsl⟩)
        { s with table := t0 } ⟨hs0, hlent, hnow0⟩
    exact ⟨after, hloop, hafter, hlentA⟩
  rw [hms, Std.bind_ok, hpm0, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases o0 with
  | none =>
    dsimp only; rw [Std.bind_ok]
    exact hrun (back0 none) _ (hnone0 rfl) (hnowBack0 none)
  | some used =>
    obtain ⟨hmtu, hlink, hextra, hnowL, hlim, hupd⟩ := hsome0 used rfl
    dsimp only
    by_cases hb : used.is_blocked = true
    · by_cases how : used.link.owed_up_len != 0#usize
      · obtain ⟨k6, hk6⟩ := Effect.Router.used_known6_ok { used with wake := 0#u64, is_blocked := false }
        simp only [ite_eq_left hb, ite_eq_left how, hk6, Std.bind_ok, Std.uncurry_apply_pair]
        exact hrun _ k6 (hupd _ hmtu hlink hextra hnowL hlim) (hnowBack0 _)
      · simp only [ite_eq_left hb, ite_eq_right how, Std.bind_ok, Std.uncurry_apply_pair]
        exact hrun _ _ (hupd _ hmtu hlink hextra hnowL hlim) (hnowBack0 _)
    · by_cases how : used.link.owed_up_len != 0#usize
      · obtain ⟨k6, hk6⟩ := Effect.Router.used_known6_ok used
        simp only [ite_eq_right hb, ite_eq_left how, hk6, Std.bind_ok, Std.uncurry_apply_pair]
        exact hrun _ k6 (hupd used hmtu hlink hextra hnowL hlim) (hnowBack0 _)
      · simp only [ite_eq_right hb, ite_eq_right how, Std.bind_ok, Std.uncurry_apply_pair]
        exact hrun _ _ (hupd used hmtu hlink hextra hnowL hlim) (hnowBack0 _)

end PollTimers

end RouterProofs.Top
