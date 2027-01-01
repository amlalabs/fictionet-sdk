import RouterProofs.Top.BridgePollExtra
import RouterProofs.Effect.Router.IndexFrame
import RouterProofs.Effect.Routes.Sort

/-! # Full `ReachableInv` over `PollReachInv` and `RouterSizedInv`

Assembles `Top.ReachableInv` over `PollReachInv` and `RouterSizedInv` from
`NonPollBasePreserves`, `ExtraPollInv`, `stepPreserves_poll_pollReachInv`,
and `stepPreserves_send_pollReachInv`. -/


open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

section PollReach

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

/-! ## 3. Full `Top.ReachableInv` over `PollReachInv` and `RouterSizedInv` -/

/-- Full `Top.ReachableInv` for `PollReachInv` and `RouterSizedInv`, lifting
Bridge 1's `NonPollBasePreserves` with Bridge 3's `poll` and `send` proofs. -/
theorem reachableInv_pollReachInv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hBase : NonPollBasePreserves driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule) :
    ReachableInv driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      (PollReachInv portsIn slotsIn slots) (RouterSizedInv portsIn routesIn) where
  madeInv := by
    intro ports routes program made taken hmade
    obtain ⟨hbase, _, _⟩ := hBase.made_new hmade
    generalize ho : (some made : Option (router.Router Ports Routes Slots R)) = o at hmade
    cases hmade with
    | noPort _ => cases ho
    | @new held listed _ result _ _ _ hportsMade _ hset hcalled =>
      cases result with
      | Err _ => cases ho
      | Ok made' =>
        obtain rfl := Option.some.inj ho
        have hnat := new_of_built hset hcalled
        obtain ⟨_, _, _, _, _, _, q, _, _, _, _, hSlotsAll, hlen2, _, _, _, _, _, hqnew, hqeq⟩ :=
          Effect.Router.new_post portRoom routeRoom slotRoom rule (recording driver) held listed program slots hnat
        have hnowLim : made.table.ports = held ∧ made.table.limit.tokens.val ≤ 10 := by
          unfold router.Router.new at hnat
          obtain ⟨_, _, n1⟩ := Library.bind_ok_inv hnat; obtain ⟨_, _, n2⟩ := Library.bind_ok_inv n1
          obtain ⟨_, _, n3⟩ := Library.bind_ok_inv n2; obtain ⟨cf, _, n4⟩ := Library.bind_ok_inv n3
          cases cf with
          | Break res =>
            cases res with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_tc_ok] at n4
              cases Library.ok_inj n4
            | Ok v => cases v
          | Continue _ =>
            obtain ⟨sSlots, _, n5⟩ := Library.bind_ok_inv n4
            dsimp only at n5
            by_cases hlt : Slice.len sSlots < 2#usize
            · rw [ite_eq_left hlt] at n5; cases Library.ok_inj n5
            · rw [ite_eq_right hlt] at n5
              obtain ⟨bf, _, n6⟩ := Library.bind_ok_inv n5
              cases bf with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at n6; cases Library.ok_inj n6
              | true =>
                simp only [↓reduceIte] at n6
                obtain ⟨_, _, n7⟩ := Library.bind_ok_inv n6
                obtain ⟨lim0, hlim0, n8⟩ := Library.bind_ok_inv n7
                obtain ⟨t0', ht0', n9⟩ := Library.bind_ok_inv n8
                obtain ⟨t', ht', n10⟩ := Library.bind_ok_inv n9
                obtain ⟨_, _, n11⟩ := Library.bind_ok_inv n10
                have hme := core.result.Result.Ok.inj (Library.ok_inj n11)
                rw [← hme]
                obtain ⟨t0'', ht0'', hp0, _, _, _, _, hlim0_eq, _, _⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes _
                obtain rfl := Library.ok_inj (ht0'.symm.trans ht0'')
                unfold table.Table.find_expiry at ht'
                obtain ⟨_, _, f1⟩ := Library.bind_ok_inv ht'; obtain ⟨_, _, f2⟩ := Library.bind_ok_inv f1
                obtain rfl := Library.ok_inj f2
                have hlimV : lim0 = { tokens := fictionet_layer_ip.icmp.BURST, last := 0#u64 } :=
                  (Library.ok_inj hlim0).symm
                exact ⟨hp0, by dsimp only; rw [hlim0_eq, hlimV]; unfold fictionet_layer_ip.icmp.BURST; dsimp only; decide⟩
        have hqEmpty : ∀ w f, Queue.Valid slotsIn made.queue made.read_by_net w f → w = [] := by
          intro w f hv
          obtain ⟨q', free', hq', _, hv'⟩ := Queue.new_spec hSlots slots (by
            obtain ⟨s', hs', hs'v⟩ := hSlots.all slots
            obtain rfl := Library.ok_inj (hSlotsAll.symm.trans hs')
            simpa [Slice.length, hs'v] using hlen2)
          obtain rfl := Library.ok_inj (hqnew.symm.trans hq')
          rw [hqeq] at hv
          exact poll_chain_det hv.wait_chain hv'.wait_chain
        have hpmInit := portsMade_now_limit driver hPlaces hportsMade
        exact {
          base := hbase
          waiting_valid := fun w f hv i hi => by rw [hqEmpty w f hv] at hi; cases hi
          link_now_le := fun p hp u hu => by rw [hnowLim.1] at hp; rw [(hpmInit p hp u hu).1]; exact Nat.zero_le _
          host_limit_le := hnowLim.2
          port_limit_le := fun p hp u hu => by rw [hnowLim.1] at hp; exact (hpmInit p hp u hu).2.1
          extra_link := fun p hp u hu => by rw [hnowLim.1] at hp; exact (hpmInit p hp u hu).2.2 }
  doesInv := by
    intro s call seen s' hs hdoes
    cases hdoes with
    | noPort _ => exact hs
    | counts _ => exact hs
    | addresses _ => exact hs
    | poll hcalled _ =>
      exact (stepPreserves_poll_pollReachInv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces hs hcalled).1
    | send hcalled =>
      exact (stepPreserves_send_pollReachInv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces hs hcalled).1
    | @setPort p _ port _ _ res _ hmade hcalled =>
      have hnat : router.Router.set_port portRoom routeRoom slotRoom rule (recording driver) s p port = ok (res, s') :=
        (Counted.router.Router.set_port.erase portRoom routeRoom slotRoom rule (recording driver) s p port (res, s')).mpr
          ⟨_, hcalled (recording driver)⟩
      have hbaseA := (hBase.set_port hs.base hmade hcalled).1
      rcases Effect.Router.set_port_post portRoom routeRoom slotRoom rule (recording driver) s p port hPorts hnat with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, s1, ports', hemp, _, hatP, hotherP, hdc⟩
      · exact hs
      · exact hs
      · obtain ⟨s1', hemp', hs1'⟩ := empty_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
          hPorts hSlots p (PollInv.mk hs rfl rfl)
        obtain rfl := Library.ok_inj (hemp.symm.trans hemp')
        have hportNowLim := portMade_now_limit driver hPlaces hmade
        have hex1 : ExtraPollInv portsIn slotsIn slots { s1 with table := { s1.table with ports := ports' } } :=
          { slots_len := hs1'.reach.base.slots_len
            queue_valid := let ⟨w, f, hv, _⟩ := hs1'.reach.base.queue_valid; ⟨w, f, hv⟩
            waiting_valid := hs1'.reach.waiting_valid
            link_now_le := fun q hq u hu => by
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
              by_cases heq : j = p.val
              · subst heq; rw [hatP] at hj; obtain rfl := Option.some.inj hj
                rw [(hportNowLim u hu).1]; exact Nat.zero_le _
              · rw [hotherP j heq] at hj; exact hs1'.reach.link_now_le q (List.mem_of_getElem? hj) u hu
            host_limit_le := hs1'.reach.host_limit_le
            port_limit_le := fun q hq u hu => by
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
              by_cases heq : j = p.val
              · subst heq; rw [hatP] at hj; obtain rfl := Option.some.inj hj; exact (hportNowLim u hu).2.1
              · rw [hotherP j heq] at hj; exact hs1'.reach.port_limit_le q (List.mem_of_getElem? hj) u hu
            extra_link := fun q hq u hu => by
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
              by_cases heq : j = p.val
              · subst heq; rw [hatP] at hj; obtain rfl := Option.some.inj hj; exact (hportNowLim u hu).2.2
              · rw [hotherP j heq] at hj; exact hs1'.reach.extra_link q (List.mem_of_getElem? hj) u hu }
        have hexA := drop_changed_extraPollInv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hex1 hdc
        exact ⟨hbaseA, hexA.waiting_valid, hexA.link_now_le, hexA.host_limit_le, hexA.port_limit_le, hexA.extra_link⟩
    | setRule hcalled =>
      have hnat : router.Router.set_rule portRoom routeRoom slotRoom rule (recording driver) s _ = ok s' :=
        (Counted.router.Router.set_rule.erase portRoom routeRoom slotRoom rule (recording driver) s _ s').mpr
          ⟨_, hcalled (recording driver)⟩
      obtain ⟨s'', hsr, hs''⟩ := set_rule_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots _ (PollInv.mk hs rfl rfl)
      obtain rfl := Library.ok_inj (hnat.symm.trans hsr)
      exact hs''.reach
    | release hcalled =>
      have hnat : router.Router.Insts.Fictionet_stackDeviceDevice.release
          portRoom routeRoom slotRoom rule (recording driver) s = ok s' :=
        (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.erase
          portRoom routeRoom slotRoom rule (recording driver) s s').mpr ⟨_, hcalled (recording driver)⟩
      rw [hBase.release_eq_free_read s] at hnat
      obtain ⟨s'', hfr, hs''⟩ := free_read_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hSlots (PollInv.mk hs rfl rfl)
      obtain rfl := Library.ok_inj (hnat.symm.trans hfr)
      exact hs''.reach
    | setRoutes hcalled =>
      have hnat : router.Router.set_routes portRoom routeRoom slotRoom rule (recording driver) s _ = ok (_, s') :=
        (Counted.router.Router.set_routes.erase portRoom routeRoom slotRoom rule (recording driver) s _ (_, s')).mpr
          ⟨_, hcalled (recording driver)⟩
      rcases Effect.Router.set_routes_post portRoom routeRoom slotRoom rule (recording driver) s _ hnat with
        ⟨_, _, rfl⟩ | ⟨_, t0, t, hprep, hfe, hdc⟩
      · exact hs
      · obtain ⟨t0', ht0', hp0, hnow0, _, _, _, hlim0, _, _⟩ :=
          RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes { s.table with routes := _ }
        obtain rfl := Library.ok_inj (hprep.symm.trans ht0')
        have ht0Eq : t0.ports = s.table.ports ∧ t0.now = s.table.now ∧ t0.limit = s.table.limit := ⟨hp0, hnow0, hlim0⟩
        have htEq : t.ports = s.table.ports ∧ t.now = s.table.now ∧ t.limit = s.table.limit := by
          unfold table.Table.find_expiry at hfe
          obtain ⟨_, _, f1⟩ := Library.bind_ok_inv hfe; obtain ⟨_, _, f2⟩ := Library.bind_ok_inv f1
          obtain rfl := Library.ok_inj f2; exact ht0Eq
        have hst : PollInv portsIn slotsIn slots (portsIn s.table.ports).length t.routes { s with table := t } :=
          { reach := {
              base := { slots_len := hs.base.slots_len, ports_inv := htEq.1 ▸ hs.base.ports_inv,
                        queue_valid := hs.base.queue_valid }
              waiting_valid := hs.waiting_valid
              link_now_le := by rw [htEq.1, htEq.2.1]; exact hs.link_now_le
              host_limit_le := by rw [htEq.2.2]; exact hs.host_limit_le
              port_limit_le := by rw [htEq.1]; exact hs.port_limit_le
              extra_link := by rw [htEq.1]; exact hs.extra_link }
            ports_len := by rw [htEq.1], routes_eq := rfl }
        obtain ⟨s'', hdc', hs''⟩ := drop_changed_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hst
        obtain rfl := Library.ok_inj (hdc.symm.trans hdc')
        exact hs''.reach
    | setIpAddrs hcalled =>
      have hnat : router.Router.set_ip_addrs portRoom routeRoom slotRoom rule (recording driver) s _ _ = ok (_, s') :=
        (Counted.router.Router.set_ip_addrs.erase portRoom routeRoom slotRoom rule (recording driver) s _ _ (_, s')).mpr
          ⟨_, hcalled (recording driver)⟩
      have hbaseA := (hBase.set_ip_addrs hs.base hcalled).1
      obtain ⟨now, o, back, hnow, hpm, hnone, hsome⟩ :=
        Effect.Router.set_ip_addrs_post portRoom routeRoom slotRoom rule (recording driver) s _ _ hnat
      obtain ⟨ms', hms', hms'v⟩ := Table.now_ms_spec portRoom routeRoom s.table
      obtain rfl := Library.ok_inj (hnow.symm.trans hms')
      cases o with
      | none =>
        obtain ⟨_, rfl⟩ := hnone rfl
        have hexA := extraPollInv_port_mut portRoom routeRoom portsIn slotsIn slots hPorts hpm none
          (extraPollInv_of_reach portsIn slotsIn slots hs) (fun _ hc => by cases hc)
        exact ⟨hbaseA, hexA.waiting_valid, hexA.link_now_le, hexA.host_limit_le, hexA.port_limit_le, hexA.extra_link⟩
      | some used =>
        obtain ⟨b, used1, hset, hbf, hbt⟩ := hsome used rfl
        obtain ⟨o', back', hpm', _, hsome'⟩ :=
          pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts _ (PollInv.mk hs rfl rfl)
        obtain ⟨hcurEq, _⟩ := Library.ok_pair_inj (hpm.symm.trans hpm')
        obtain ⟨_, hlink, hextra, hnowL, hlim, _⟩ := hsome' used hcurEq.symm
        obtain ⟨hnow1, hlim1⟩ := hPlaces.set_ip_addrs_now_limit used used1 now _ b (by omega) hset
        have hextra1 := places_used_set_ip_addrs_extra_inv hlink hextra hset
        have hex1 := extraPollInv_port_mut portRoom routeRoom portsIn slotsIn slots hPorts hpm (some used1)
          (extraPollInv_of_reach portsIn slotsIn slots hs) (fun u hu => by
            obtain rfl := Option.some.inj hu; exact ⟨by omega, by rw [hlim1]; exact hlim, hextra1⟩)
        cases b with
        | false =>
          obtain ⟨_, rfl⟩ := hbf rfl
          exact ⟨hbaseA, hex1.waiting_valid, hex1.link_now_le, hex1.host_limit_le, hex1.port_limit_le, hex1.extra_link⟩
        | true =>
          obtain ⟨_, hdc⟩ := hbt rfl
          have hexA := drop_changed_extraPollInv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
            hPorts hRoutes hSlots hex1 hdc
          exact ⟨hbaseA, hexA.waiting_valid, hexA.link_now_le, hexA.host_limit_le, hexA.port_limit_le, hexA.extra_link⟩
    | @deviceMut p dev _ lent back hcalled =>
      have hnat : router.Router.device_mut portRoom routeRoom slotRoom rule (recording driver) s p = ok (lent, back) :=
        (Counted.router.Router.device_mut.erase portRoom routeRoom slotRoom rule (recording driver) s p (lent, back)).mpr
          ⟨_, hcalled (recording driver)⟩
      obtain ⟨sl, all_back, cur, at_back, _, hslVal, hat_ok, hpmut, _⟩ :=
        Table.port_mut_spec hPorts routeRoom s.table p (fun sl' => by
          obtain ⟨c, b, hok, hf⟩ := poll_at_mut_frame_ok sl' p; exact ⟨c, b, hok, hf.1⟩)
      obtain ⟨rback, hdm, hrback⟩ :=
        Effect.Router.device_mut_ok portRoom routeRoom slotRoom rule (recording driver) s p hpmut
      obtain ⟨hpair1, hpair2⟩ := Library.ok_pair_inj (hnat.symm.trans hdm)
      have hbaseInv : RouterInv portsIn routesIn slotsIn (portsIn s.table.ports).length (slotsIn slots).length
          ⟨(portsIn s.table.ports).length, (routesIn s.table.routes).length, 0⟩ s :=
        ⟨rfl, Nat.le_refl _, Nat.le_refl _, hs.base.slots_len, hs.base.ports_inv, hs.base.queue_valid⟩
      have hdmInv := RouterInv.preserves_deviceMut driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
        hPorts (device := dev) hbaseInv (fun sl' cur' ab' hok' => hBase.at_mut_val sl' p cur' ab' hok') hcalled
      have hbaseA : RouterBaseInv portsIn slotsIn slots (back (lent.map ({ · with device := dev }))) :=
        ofRouterInvBase portsIn routesIn slotsIn slots hdmInv
      cases hcur : cur with
      | none =>
        have hnone : lent.map ({ · with device := dev }) = none := by rw [hpair1, hcur]; rfl
        have heq : back (lent.map ({ · with device := dev })) =
            { s with table := { s.table with ports := all_back (at_back none) } } := by
          rw [hpair2, hnone]; have h1 := hrback (.new dev); rw [hcur] at h1; simpa only [Option.map_none] using h1
        have hexA := extraPollInv_port_mut portRoom routeRoom portsIn slotsIn slots hPorts (hcur ▸ hpmut) none
          (extraPollInv_of_reach portsIn slotsIn slots hs) (fun _ hc => by cases hc)
        rw [heq]; exact ⟨heq ▸ hbaseA, hexA.waiting_valid, hexA.link_now_le, hexA.host_limit_le, hexA.port_limit_le, hexA.extra_link⟩
      | some used =>
        have hsome : lent.map ({ · with device := dev }) = some { used.device with device := dev } := by
          rw [hpair1, hcur]; rfl
        have heq : back (lent.map ({ · with device := dev })) =
            { s with table := { s.table with ports := all_back (at_back (some { used with device := { used.device with device := dev } })) } } := by
          rw [hpair2, hsome]; have h1 := hrback { used.device with device := dev }
          rw [hcur] at h1; simpa only [Option.map_some] using h1
        obtain ⟨o', back', hpm', _, hsome'⟩ :=
          pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts p (PollInv.mk hs rfl rfl)
        obtain ⟨hcurEq, _⟩ := Library.ok_pair_inj ((hcur ▸ hpmut).symm.trans hpm')
        obtain ⟨_, _, hextra, hnowL, hlim, _⟩ := hsome' used hcurEq.symm
        have hexA := extraPollInv_port_mut portRoom routeRoom portsIn slotsIn slots hPorts (hcur ▸ hpmut)
          (some { used with device := { used.device with device := dev } })
          (extraPollInv_of_reach portsIn slotsIn slots hs) (fun u hu => by
            obtain rfl := Option.some.inj hu; exact ⟨hnowL, hlim, hextra⟩)
        rw [heq]; exact ⟨heq ▸ hbaseA, hexA.waiting_valid, hexA.link_now_le, hexA.host_limit_le, hexA.port_limit_le, hexA.extra_link⟩
    | receive hcalled =>
      have hnat : router.Router.Insts.Fictionet_stackDeviceDevice.receive
          portRoom routeRoom slotRoom rule (recording driver) s _ = ok (_, s') :=
        (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive.erase
          portRoom routeRoom slotRoom rule (recording driver) s _ (_, s')).mpr ⟨_, hcalled (recording driver)⟩
      obtain ⟨s1, s2, o, hfr, hadv, hfh, hnone, hsome⟩ :=
        Effect.Router.receive_post portRoom routeRoom slotRoom rule (recording driver) s _ hnat
      have hs0 : PollInv portsIn slotsIn slots (portsIn s.table.ports).length s.table.routes
          { s with table := { s.table with has_net := true } } :=
        ⟨⟨⟨hs.base.slots_len, hs.base.ports_inv, hs.base.queue_valid⟩,
          hs.waiting_valid, hs.link_now_le, hs.host_limit_le, hs.port_limit_le, hs.extra_link⟩, rfl, rfl⟩
      obtain ⟨s1', hfr', hs1'⟩ := free_read_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hSlots hs0
      obtain rfl := Library.ok_inj (hfr.symm.trans hfr')
      obtain ⟨s2', hadv', hs2'⟩ := advance_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots _ hs1'
      obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
      cases o with
      | none => obtain ⟨_, rfl⟩ := hnone rfl; exact hs2'.reach
      | some place =>
        obtain ⟨sl, t, q, _, _, _, _, ht, hrem, _, _, _, rfl⟩ := hsome place rfl
        have hbaseA := (hBase.receive hs.base hcalled).1
        obtain ⟨t', ht', hst'⟩ := table_one_goes_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts sl.origin hs2'
        obtain rfl := Library.ok_inj (ht.symm.trans ht')
        obtain ⟨sl0, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
        have hc := pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
          (numPorts := (portsIn s.table.ports).length) (routes := s.table.routes) hPorts hSlots hlen0
        obtain ⟨o', hfh', hfhPost⟩ := Effect.Host.first_for_host_ok portRoom routeRoom slotRoom rule (recording driver) s2
          (ValidPlace slotsIn s2) (Slice.len sl0)
          ⟨hc.len s2 hs2', fun pl hpl => hc.slot s2 pl hs2' hpl, fun pl hpl => hc.after s2 pl hs2' hpl⟩ (hc.first s2 hs2')
        obtain rfl := Library.ok_inj (hfh.symm.trans hfh')
        obtain ⟨⟨w2, f2, w2', hv2, hpin2⟩, _, _, _⟩ := hfhPost place rfl
        have hat_lt := Queue.chain_lt hv2.wait_chain _ (poll_placeIn_at_mem hpin2)
        obtain ⟨_, q', hrem', _, _, _, _, hlt_bef, hge_bef⟩ := Queue.remove_spec hSlots s2.queue place hat_lt
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hrem.symm.trans hrem')
        obtain ⟨_, qV, _, hremV, hgbV, _, hvV⟩ := Queue.valid_remove_give_back hSlots s2.queue s2.read_by_net hv2 place w2' hpin2
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hrem.symm.trans hremV)
        have hsub := poll_placeIn_sub hpin2
        refine ⟨hbaseA, fun wA fA hvA i hi hltA => ?_, hst'.reach.link_now_le, hst'.reach.host_limit_le, hst'.reach.port_limit_le, hst'.reach.extra_link⟩
        have hwEq : wA = w2' := by
          have hwc : Queue.Chain (slotsIn q.slots) q.first w2' := by
            have hch : ∀ (v : memory.Slot MTU) (head : Usize) (xs : List Nat),
                Queue.Chain ((slotsIn q.slots).set place.at.val v) head xs →
                place.at.val ∉ xs → Queue.Chain (slotsIn q.slots) head xs := by
              intro v head xs hc'
              induction hc' with
              | nil hge => intro _; exact .nil (by rw [List.length_set] at hge; exact hge)
              | @cons hd _ hlt _ ih =>
                intro hnm
                have hlt' : hd.val < (slotsIn q.slots).length := by rw [List.length_set] at hlt; exact hlt
                have hne : place.at.val ≠ hd.val := fun eq => hnm (eq ▸ List.mem_cons_self ..)
                refine .cons hlt' ?_
                rw [List.getElem_set_ne hne hlt] at ih
                exact ih (fun hm => hnm (List.mem_cons_of_mem _ hm))
            exact hch _ q.first w2' (by
              obtain ⟨q2'', hgb2, hslots2, hfirst2, _, _, _⟩ := Queue.give_back_spec hSlots q place.at (by
                by_cases hb : place.before.val < (slotsIn s2.queue.slots).length
                · rw [(hlt_bef hb).2, List.length_set]; exact hat_lt
                · rw [(hge_bef (by omega)).2]; exact hat_lt)
              obtain rfl := Library.ok_inj (hgbV.symm.trans hgb2)
              have hwcV := hvV.wait_chain
              rw [hslots2, hfirst2] at hwcV
              exact hwcV) (fun hm => hvV.disjoint_wf place.at.val hm (List.mem_cons_self ..))
          exact poll_chain_det hvA.wait_chain hwc
        subst hwEq
        have horig := hs2'.reach.waiting_valid w2 f2 hv2 i (hsub i hi) (by
          by_cases hb : place.before.val < (slotsIn s2.queue.slots).length
          · rw [(hlt_bef hb).2, List.length_set] at hltA; exact hltA
          · rw [(hge_bef (by omega)).2] at hltA; exact hltA)
        by_cases hb : place.before.val < (slotsIn s2.queue.slots).length
        · have hslq := (hlt_bef hb).2
          by_cases heq : place.before.val = i
          · subst i
            have hget : (slotsIn q.slots)[place.before.val]'hltA =
                { (slotsIn s2.queue.slots)[place.before.val]'hb with
                  next := ((slotsIn s2.queue.slots)[place.at.val]'hat_lt).next } := by
              simp only [hslq]; exact List.getElem_set_self (by rw [List.length_set]; exact hb)
            rw [hget]
            exact ⟨horig.len_pos, horig.len_le_max, horig.v4_valid, horig.v4_hop_v4, horig.non4_sent⟩
          · have hget : (slotsIn q.slots)[i]'hltA =
                (slotsIn s2.queue.slots)[i]'(by rw [hslq, List.length_set] at hltA; exact hltA) := by
              simp only [hslq]; exact List.getElem_set_ne heq (by simpa only [hslq] using hltA)
            rw [hget]; exact horig
        · have hslq := (hge_bef (by omega)).2
          have hget : (slotsIn q.slots)[i]'hltA = (slotsIn s2.queue.slots)[i]'(by rw [hslq] at hltA; exact hltA) := by
            simp only [hslq]
          rw [hget]; exact horig
    | noRoom hcalled =>
      have hnat : router.Router.Insts.Fictionet_stackDeviceDevice.transmit
          portRoom routeRoom slotRoom rule (recording driver) s _ _ = ok (none, _) :=
        (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
          portRoom routeRoom slotRoom rule (recording driver) s _ _ (none, _)).mpr ⟨_, hcalled (recording driver)⟩
      obtain ⟨s1, hadv, hnone, _⟩ :=
        Effect.Router.transmit_post portRoom routeRoom slotRoom rule (recording driver) s _ _ hnat
      obtain ⟨s1', hadv', hs1'⟩ :=
        advance_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots _ (PollInv.mk hs rfl rfl)
      obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
      rw [hnone rfl none]
      obtain ⟨w1, f1, hv1, hfit1⟩ := hs1'.reach.base.queue_valid
      exact {
        base := { slots_len := hs1'.reach.base.slots_len, ports_inv := hs1'.reach.base.ports_inv,
                  queue_valid := ⟨w1, f1, hv1, ⟨hfit1.waiting_fit, hfit1.read_fit, (fun hc => by cases hc)⟩⟩ }
        waiting_valid := hs1'.reach.waiting_valid
        link_now_le := hs1'.reach.link_now_le, host_limit_le := hs1'.reach.host_limit_le
        port_limit_le := hs1'.reach.port_limit_le, extra_link := hs1'.reach.extra_link }
    | @transmit now packet lent _ back hlong hcalled =>
      have hnat : router.Router.Insts.Fictionet_stackDeviceDevice.transmit
          portRoom routeRoom slotRoom rule (recording driver) s now packet.len = ok (some lent, back) :=
        (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
          portRoom routeRoom slotRoom rule (recording driver) s now packet.len (some lent, back)).mpr
          ⟨_, hcalled (recording driver)⟩
      obtain ⟨s1, hadv, _, hsome⟩ :=
        Effect.Router.transmit_post portRoom routeRoom slotRoom rule (recording driver) s now packet.len hnat
      obtain ⟨s1', hadv', hs1'⟩ :=
        advance_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots now (PollInv.mk hs rfl rfl)
      obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
      obtain ⟨_, _, qback, _, rback, hqmut, _, _, hbackEq⟩ := hsome lent rfl
      rw [hbackEq (some packet)]
      have hbaseA := (hBase.transmit hs.base hlong hcalled).1
      rw [hbackEq (some packet)] at hbaseA
      obtain ⟨w1, f1, hv1, _⟩ := hs1'.reach.base.queue_valid
      obtain ⟨qback2, hmut2, hback2⟩ := Queue.valid_at_hand_mut hSlots s1.queue s1.read_by_net hv1
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hqmut.symm.trans hmut2)
      obtain ⟨hslots2, hv2⟩ := hback2 (rback packet)
      refine {
        base := hbaseA
        waiting_valid := fun wA fA hvA i hi hltA => ?_
        link_now_le := hs1'.reach.link_now_le, host_limit_le := hs1'.reach.host_limit_le
        port_limit_le := hs1'.reach.port_limit_le, extra_link := hs1'.reach.extra_link }
      have hwEq : wA = w1 := poll_chain_det hvA.wait_chain hv2.wait_chain
      subst hwEq
      have hne : s1.queue.at_hand.val ≠ i := fun eq => hv1.at_hand_not_wait (eq ▸ hi)
      dsimp only [Option.getD] at hltA ⊢
      have hget : (slotsIn (qback (rback packet)).slots)[i]'hltA =
          (slotsIn s1.queue.slots)[i]'(by rw [hslots2, List.length_set] at hltA; exact hltA) := by
        simp only [hslots2]; exact List.getElem_set_ne hne (by simpa only [hslots2] using hltA)
      rw [hget]
      exact hs1'.reach.waiting_valid wA f1 hv1 i hi (by rw [hslots2, List.length_set] at hltA; exact hltA)
  madeSized := by
    intro ports routes program made taken n hmade hsmall
    obtain ⟨_, hp, hr⟩ := hBase.made_new hmade
    refine ⟨hp ▸ hsmall.1, hr ▸ hsmall.2.1, ?_⟩
    generalize ho : (some made : Option (router.Router Ports Routes Slots R)) = o at hmade
    cases hmade with
    | noPort _ => cases ho
    | @new held listed _ result _ _ _ _ _ hset hcalled =>
      cases result with
      | Err _ => cases ho
      | Ok _ =>
        obtain rfl := Option.some.inj ho
        have hnat := new_of_built hset hcalled
        obtain ⟨_, _, _, _, _, _, _, t0, t1, _, _, _, _, _, _, _, hprep, hfe, _, _⟩ :=
          Effect.Router.new_post portRoom routeRoom slotRoom rule (recording driver) held listed program slots hnat
        obtain ⟨t1', ht1', _, _, _, _, _, _, _, hidx1⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes t0
        obtain rfl := Library.ok_inj (hprep.symm.trans ht1')
        have hfr := Table.find_expiry_frame portRoom hRoutes t1 made.table hfe
        have hfi := Effect.Router.table_find_expiry_index hfe
        rw [hfr.2.1, hfi]
        exact Work.indexBitsLe_of_indexMatches hidx1.indexMatches
  doesSized := by
    intro s call seen s' n hs hsz hdoes hwin
    have hhead := hwin (call, seen) List.mem_cons_self
    cases hdoes with
    | noPort _ => exact hsz
    | counts _ => exact hsz
    | addresses _ => exact hsz
    | setPort hmade hcalled =>
      obtain ⟨_, hp, hr⟩ := hBase.set_port hs.base hmade hcalled
      have hnat := (Counted.router.Router.set_port.erase portRoom routeRoom slotRoom rule (recording driver) s _ _ (_, s')).mpr ⟨_, hcalled (recording driver)⟩
      exact ⟨hp ▸ hsz.1, hr ▸ hsz.2.1, by rw [hr, Effect.Router.set_port_index hnat]; exact hsz.2.2⟩
    | setIpAddrs hcalled =>
      obtain ⟨_, hp, hr⟩ := hBase.set_ip_addrs hs.base hcalled
      have hnat := (Counted.router.Router.set_ip_addrs.erase portRoom routeRoom slotRoom rule (recording driver) s _ _ (_, s')).mpr ⟨_, hcalled (recording driver)⟩
      exact ⟨hp ▸ hsz.1, hr ▸ hsz.2.1, by rw [hr, Effect.Router.set_ip_addrs_index hnat]; exact hsz.2.2⟩
    | setRoutes hcalled =>
      obtain ⟨_, hp, hr⟩ := hBase.set_routes hs.base hcalled
      have hnat := (Counted.router.Router.set_routes.erase portRoom routeRoom slotRoom rule (recording driver) s _ (_, s')).mpr ⟨_, hcalled (recording driver)⟩
      refine ⟨hp ▸ hsz.1, hr.elim (fun h => h ▸ hsz.2.1) (fun h => h ▸ hhead.1), ?_⟩
      rcases Effect.Router.set_routes_post portRoom routeRoom slotRoom rule (recording driver) s _ hnat with
        ⟨_, _, rfl⟩ | ⟨_, t0, t, hprep, hfe, hdc⟩
      · exact hsz.2.2
      · obtain ⟨t0', ht0', hp0, hnow0, _, _, _, hlim0, _, hidx0⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes _
        obtain rfl := Library.ok_inj (hprep.symm.trans ht0')
        have hfr := Table.find_expiry_frame portRoom hRoutes t0 t hfe
        have hfi := Effect.Router.table_find_expiry_index hfe
        have hdi := Effect.Router.drop_changed_index hdc
        have ht0Eq : t0.ports = s.table.ports ∧ t0.now = s.table.now ∧ t0.limit = s.table.limit := ⟨hp0, hnow0, hlim0⟩
        have hst : PollInv portsIn slotsIn slots (portsIn s.table.ports).length t.routes { s with table := t } :=
          { reach := {
              base := { slots_len := hs.base.slots_len, ports_inv := (hfr.1.trans ht0Eq.1) ▸ hs.base.ports_inv,
                        queue_valid := hs.base.queue_valid }
              waiting_valid := hs.waiting_valid
              link_now_le := by rw [hfr.1, ht0Eq.1, hfr.2.2.1, ht0Eq.2.1]; exact hs.link_now_le
              host_limit_le := by rw [hfr.2.2.2.2.2.1, ht0Eq.2.2]; exact hs.host_limit_le
              port_limit_le := by rw [hfr.1, ht0Eq.1]; exact hs.port_limit_le
              extra_link := by rw [hfr.1, ht0Eq.1]; exact hs.extra_link }
            ports_len := by rw [hfr.1, ht0Eq.1], routes_eq := rfl }
        obtain ⟨s'', hdc', hs''⟩ := drop_changed_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hst
        obtain rfl := Library.ok_inj (hdc.symm.trans hdc')
        rw [hs''.routes_eq, hfr.2.1, hdi, hfi]
        exact Work.indexBitsLe_of_indexMatches hidx0.indexMatches
    | setRule hcalled =>
      obtain ⟨_, hp, hr⟩ := hBase.set_rule hs.base hcalled
      have hnat := (Counted.router.Router.set_rule.erase portRoom routeRoom slotRoom rule (recording driver) s _ s').mpr ⟨_, hcalled (recording driver)⟩
      exact ⟨hp ▸ hsz.1, hr ▸ hsz.2.1, by rw [hr, Effect.Router.set_rule_index hnat]; exact hsz.2.2⟩
    | @deviceMut _ dev _ _ back hcalled =>
      have hbaseInv : RouterInv portsIn routesIn slotsIn (portsIn s.table.ports).length (slotsIn slots).length n s :=
        ⟨rfl, hsz.1, hsz.2.1, hs.base.slots_len, hs.base.ports_inv, hs.base.queue_valid⟩
      have hdm := RouterInv.preserves_deviceMut driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
        hPorts (device := dev) hbaseInv (fun sl cur ab hok => hBase.at_mut_val sl _ cur ab hok) hcalled
      have hnat := (Counted.router.Router.device_mut.erase portRoom routeRoom slotRoom rule (recording driver) s _ _).mpr ⟨_, hcalled (recording driver)⟩
      have hri := Effect.Router.device_mut_index hnat
      have hreq : ∀ d, (routesIn (back d).table.routes).length = (routesIn s.table.routes).length := by
        intro d
        unfold router.Router.device_mut at hnat
        obtain ⟨⟨o1, pback⟩, hpm, h1⟩ := Library.bind_ok_inv hnat
        have hpr : ∀ u, (pback u).routes = s.table.routes := by
          unfold table.Table.port_mut at hpm
          obtain ⟨⟨_, _⟩, _, hp1⟩ := Library.bind_ok_inv hpm
          obtain ⟨⟨_, _⟩, _, hp2⟩ := Library.bind_ok_inv hp1
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hp2; intro _; rfl
        cases o1 <;> obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1
        · rw [hpr]
        · cases d <;> rw [hpr]
      exact ⟨hdm.ports_len ▸ hdm.ports_le, hdm.routes_le, by rw [hreq _, hri _]; exact hsz.2.2⟩
    | poll hcalled _ =>
      obtain ⟨_, hp, hr⟩ := stepPreserves_poll_pollReachInv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces hs hcalled
      have hnat := (Counted.router.Router.poll.erase portRoom routeRoom slotRoom rule (recording driver) s _ s').mpr ⟨_, hcalled⟩
      exact ⟨hp ▸ hsz.1, hr ▸ hsz.2.1, by rw [hr, Effect.Router.poll_index hnat]; exact hsz.2.2⟩
    | receive hcalled =>
      obtain ⟨_, hp, hr⟩ := hBase.receive hs.base hcalled
      have hnat := (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive.erase portRoom routeRoom slotRoom rule (recording driver) s _ (_, s')).mpr ⟨_, hcalled (recording driver)⟩
      exact ⟨hp ▸ hsz.1, hr ▸ hsz.2.1, by rw [hr, Effect.Router.receive_index hnat]; exact hsz.2.2⟩
    | release hcalled =>
      have hbaseInv : RouterInv portsIn routesIn slotsIn (portsIn s.table.ports).length (slotsIn slots).length n s :=
        ⟨rfl, hsz.1, hsz.2.1, hs.base.slots_len, hs.base.ports_inv, hs.base.queue_valid⟩
      have hrel := RouterInv.preserves_release driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
        hSlots hbaseInv (hBase.release_eq_free_read s) hcalled
      have hnat := (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.erase portRoom routeRoom slotRoom rule (recording driver) s s').mpr ⟨_, hcalled (recording driver)⟩
      have hri := Effect.Router.release_index hnat
      have hreq : s'.table.routes = s.table.routes := by
        rw [hBase.release_eq_free_read s] at hnat
        unfold router.Router.free_read at hnat
        cases hrb : s.read_by_net with
        | none => rw [hrb] at hnat; dsimp only at hnat; obtain rfl := Library.ok_inj hnat; rfl
        | some _ => rw [hrb] at hnat; dsimp only at hnat; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hnat; obtain rfl := Library.ok_inj h1; rfl
      exact ⟨hrel.ports_len ▸ hrel.ports_le, hrel.routes_le, by rw [hreq, hri]; exact hsz.2.2⟩
    | noRoom hcalled =>
      obtain ⟨_, hp, hr⟩ := hBase.no_room hs.base hcalled
      have hnat := (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase portRoom routeRoom slotRoom rule (recording driver) s _ _ _).mpr ⟨_, hcalled (recording driver)⟩
      exact ⟨hp ▸ hsz.1, hr ▸ hsz.2.1, by rw [hr, Effect.Router.transmit_index hnat none]; exact hsz.2.2⟩
    | transmit hlong hcalled =>
      obtain ⟨_, hp, hr⟩ := hBase.transmit hs.base hlong hcalled
      have hnat := (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase portRoom routeRoom slotRoom rule (recording driver) s _ _ _).mpr ⟨_, hcalled (recording driver)⟩
      exact ⟨hp ▸ hsz.1, hr ▸ hsz.2.1, by rw [hr, Effect.Router.transmit_index hnat _]; exact hsz.2.2⟩
    | send hcalled =>
      obtain ⟨_, hp, hr⟩ := stepPreserves_send_pollReachInv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces hs hcalled
      have hnat := (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send.erase portRoom routeRoom slotRoom rule (recording driver) s s').mpr ⟨_, hcalled (recording driver)⟩
      exact ⟨hp ▸ hsz.1, hr ▸ hsz.2.1, by rw [hr, Effect.Router.send_index hnat]; exact hsz.2.2⟩

end PollReach

end RouterProofs.Top
