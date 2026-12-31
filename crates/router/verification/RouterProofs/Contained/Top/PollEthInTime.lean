import RouterProofs.Contained.Top.PollServe

/-! # Post-poll waiting-packet classification on unrefused bare-IP and Ethernet ports

Instantiates `PollServe.poll_loop2_policy` once for bare-IP ports
(`places_kept_bare_ip_absent`) and once for Ethernet ports
(`places_kept_eth_waiting_post`), sharing the `Router.poll` phase decomposition. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

private theorem poll_loop2_policy {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {ms : Nat} (pol : LinkServePolicy ms) (ports target : Usize) :
    ∀ (k : Nat) (s after : router.Router Ports Routes Slots R) (port : Usize) (waiting free : List Nat),
      ports.val - port.val = k →
      s.table.now.micros.val.toNat / 1000 = ms → 0 ≤ s.table.now.micros.val →
      Queue.Valid slotsIn s.queue s.read_by_net waiting free →
      router.Router.poll_loop2 portRoom routeRoom slotRoom rule (recording driver) s ports port = ok after →
      ∃ waiting' free',
        Queue.Valid slotsIn after.queue after.read_by_net waiting' free' ∧
        (target.val < port.val → ∀ l_cur,
          AllPolicySlotsOk pol l_cur (slotsIn s.queue.slots) waiting target →
          AllPolicySlotsOk pol l_cur (slotsIn after.queue.slots) waiting' target) ∧
        (port.val ≤ target.val → target.val < ports.val →
          refusalsAt (portsIn after.table.ports) target.val = refusalsAt (portsIn s.table.ports) target.val →
          ∀ u0 : interface.Used (Recorded D),
            ((portsIn s.table.ports)[target.val]?).bind (·.used) = some u0 → pol.Ready u0.link →
            ∃ u1, ((portsIn after.table.ports)[target.val]?).bind (·.used) = some u1 ∧
              AllPolicySlotsOk pol u1.link (slotsIn after.queue.slots) waiting' target) := by
  intro k; induction k with
  | zero =>
    intro s after port waiting free _ _ _ hv hrun
    rw [router.Router.poll_loop2.eq_def] at hrun
    rw [ite_eq_right (by scalar_tac)] at hrun; obtain rfl := Library.ok_inj hrun
    exact ⟨waiting, free, hv, fun _ _ h => h, fun hge hlt => by omega⟩
  | succ k ih =>
    intro s after port waiting free hk hnow hnn hv hrun
    rw [router.Router.poll_loop2.eq_def] at hrun
    have hlt : port < ports := by scalar_tac
    rw [ite_eq_left hlt] at hrun
    obtain ⟨s1, hsrv, h1⟩ := Library.bind_ok_inv hrun
    obtain ⟨port1, hport1, _⟩ := Loop.loopIndex_next port ports hlt; rw [hport1, bind_ok] at h1
    obtain ⟨hsr1, hnow1, w1, f1, hv1, hpres1, hpol1⟩ :=
      serve_policy portRoom routeRoom slotRoom hPorts hSlots rule driver pol hnow hnn hv hsrv
    obtain ⟨hm2, _, hlt2, _⟩ :=
      poll_loop2_refusals_and_prepare portRoom routeRoom slotRoom hPorts rule driver ports _ s1 after port1 rfl h1
    obtain ⟨w2, f2, hv2, hpres2, hpol2⟩ :=
      ih s1 after port1 w1 f1 (by omega) (hnow1.symm ▸ hnow) (hnow1.symm ▸ hnn) hv1 h1
    refine ⟨w2, f2, hv2, fun htlt l_cur hall =>
      hpres2 (by omega) l_cur (hpres1 (fun heq => by subst heq; omega) l_cur hall),
      fun hge hplt href u0 hu0 hru0 => ?_⟩
    by_cases heq : port = target
    · subst heq
      have hle1 := refusalsAt_le_of_mono hsr1.1 port.val; have hle2 := refusalsAt_le_of_mono hm2 port.val
      obtain ⟨u1, hu1, hall1⟩ := hpol1 rfl (by omega) u0 hu0 hru0
      have m2 := hlt2 port.val (by omega)
      obtain ⟨u2, hu2, hlink2⟩ : ∃ u2, ((portsIn after.table.ports)[port.val]?).bind (·.used) = some u2 ∧ u2.link = u1.link := by
        cases a1 : (portsIn s1.table.ports)[port.val]? <;> cases a2 : (portsIn after.table.ports)[port.val]? <;>
          simp only [a1, a2] at m2 hu1
        · cases hu1
        · cases m2
        · cases m2
        · rename_i p1 p2; rcases p1 with ⟨o1⟩; rcases p2 with ⟨o2⟩
          cases o1 <;> cases o2 <;> simp only [Option.bind_some] at m2 hu1
          · cases hu1
          · cases m2
          · cases m2
          · rename_i x1 x2; obtain rfl := Option.some.inj hu1; exact ⟨x2, rfl, m2.1⟩
      exact ⟨u2, hu2, hlink2 ▸ hpres2 (by omega) u1.link hall1⟩
    · have hne : target.val ≠ port.val := fun h => heq (UScalar.eq_of_val_eq h.symm)
      have href1 := portsServeRel_ne_refusals hsr1 hne
      obtain ⟨u1, hu1, hlink1⟩ := used_of_serveRel_ne hsr1 hne hu0
      exact hpol2 (by omega) hplt (href.trans href1.symm) u1 hu1 (hlink1 ▸ hru0)

/-! ## 1. Bare-IP and Ethernet `LinkServePolicy` instances -/

private theorem places_header_bare_ip_no_later {l l' : PLink}
    {req : fictionet_interface_packets.Frame U32}
    {ans : fictionet_core.layer.Sending fictionet_interface_frames.Device
      fictionet_interface_datagrams.SendRefusal}
    (hip : l.medium = .Ip)
    (hhdr : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      placesMem l req = ok (ans, l')) :
    ans ≠ .Later ∧ l' = { l with neighbour_hint := l'.neighbour_hint } := by
  refine ⟨fun hlat => ?_, LinkEffect.header_frame placesMem hhdr⟩
  subst hlat
  cases (LinkEffect.header_effect placesMem l req .Later).mp
      (LinkEffect.header_answer_of_ok placesMem l l' req .Later hhdr) with
  | v4 _ heth _ _ | v6 _ _ heth _ _ => rw [hip] at heth; cases heth

private theorem places_failed4_loop_false_of_zero (now : U64) (addr : U32)
    (nbs : Slice fictionet_layer_link.Neighbour)
    (hz : ∀ n ∈ nbs.val, n.failed.until = 0#u64) :
    ∀ (k : Nat) (at_ : Usize), nbs.length - at_.val = k → at_.val ≤ nbs.length →
      fictionet_layer_link.Link.failed4_loop now addr nbs at_ = ok false := by
  intro k; induction k with
  | zero => intro at_ _ _; rw [fictionet_layer_link.Link.failed4_loop.eq_1, ite_eq_right (by scalar_tac)]
  | succ k ih =>
    intro at_ hk hle
    rw [fictionet_layer_link.Link.failed4_loop.eq_1, ite_eq_left (by scalar_tac)]
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec nbs at_ (by omega))
    obtain ⟨nxt, hnxt, _⟩ := Loop.loopIndex_next at_ (Slice.len nbs) (by scalar_tac)
    rw [hn, Std.bind_ok]
    have hmem : n ∈ nbs.val := by
      rw [hnv]; exact List.getElem_mem (show at_.val < nbs.val.length by simpa [Slice.length] using (by omega : at_.val < nbs.length))
    have hnotlt : ¬ (now < n.failed.until) := by rw [hz n hmem]; scalar_tac
    by_cases heq : n.failed.address = addr
    · simp only [heq, hnotlt, ↓reduceIte, hnxt, Std.bind_ok]; exact ih nxt (by omega) (by omega)
    · simp only [heq, ↓reduceIte, hnxt, Std.bind_ok]; exact ih nxt (by omega) (by omega)

private theorem places_resolution_failed_bare_ip_false {l : PLink}
    (hextra : Top.ExtraSettleInv l) (hq : Link.PlacesBareIpQuiet l)
    (hop : fictionet_core.addresses.Address) :
    fictionet_layer_link.Link.resolution_failed placesMem l hop = ok false := by
  unfold fictionet_layer_link.Link.resolution_failed
  cases hop with
  | V4 a =>
    unfold fictionet_layer_link.Link.failed4; simp only [lift, Std.bind_ok]
    change (do
      let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref l.neighbours
      fictionet_layer_link.Link.failed4_loop l.now (core.num.U32.from_be_bytes a) nbs 0#usize) = ok false
    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    exact places_failed4_loop_false_of_zero l.now (core.num.U32.from_be_bytes a) l.neighbours.to_slice
      (by simpa [Array.val_to_slice] using hq.neighbours_failed_zero)
      l.neighbours.to_slice.length 0#usize (by scalar_tac) (Nat.zero_le _)
  | V6 a =>
    obtain ⟨idx, hidx, _⟩ := Top.places_nd_place_ok l.nd (core.num.U128.from_be_bytes a)
    obtain ⟨hle, hfound, _⟩ := Top.places_nd_place_spec hidx
    have hidx8 : idx = 8#usize := by
      by_contra hne
      have hlt : idx.val < 8 := by have : idx.val ≠ 8 := fun h8 => hne (UScalar.eq_of_val_eq h8); omega
      obtain ⟨ha0, hmap⟩ := hfound hlt
      cases hg : l.nd.cache.val[idx.val]? with
      | none => rw [hg] at hmap; cases hmap
      | some n => rw [hg] at hmap; exact ha0 ((Option.some.inj hmap).symm.trans (hextra.ip_cache_empty hq.medium_ip idx.val hlt n hg))
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice fictionet_layer_link.nd.Neighbour6)
        l.nd.cache.to_slice idx = ok none := by
      change ok l.nd.cache.to_slice.val[idx.val]? = ok none
      rw [Array.val_to_slice, hidx8, List.getElem?_eq_none (by simp [l.nd.cache.property])]
    simp only [LinkLayerState.array_as_ref_eq, lift, hidx, hget, Std.bind_ok, core.option.Option.is_some_and]

private def bareIpServePolicy (ms : Nat) : LinkServePolicy ms where
  Ready := fun l => Link.PlacesBareIpQuiet l ∧ Top.ExtraSettleInv l
  Pres := fun _ _ => True
  WaitOk := fun _ _ _ _ => False
  pres_refl := fun _ => trivial
  pres_trans := fun _ _ => trivial
  waitOk_mono := fun _ h => h
  unblocked := fun ⟨hq, hx⟩ hunb =>
    have heq : _ = _ := Library.ok_inj (hunb.symm.trans (LinkEffect.unblocked_eq placesMem _))
    ⟨by rw [heq]; exact ⟨hq.medium_ip, hq.neighbours_empty, hq.neighbours_failed_zero,
      hq.neighbours_used_zero, hq.own_assigned, hq.owed_len_zero, hq.owed_up_no_unreach⟩,
     Top.places_unblocked_extra_inv hx hunb⟩
  advance := fun ⟨hq, hx⟩ _ hadv =>
    have heq : _ = _ := Library.ok_inj (hadv.symm.trans (LinkEffect.advance_eq placesMem _ _))
    ⟨⟨heq ▸ hq.advance _, Top.places_advance_extra_inv hx hadv⟩, trivial⟩
  header := fun ⟨hq, hx⟩ hhdr =>
    have hfr := LinkEffect.header_frame placesMem hhdr
    ⟨⟨⟨by rw [hfr]; exact hq.medium_ip, by rw [hfr]; exact hq.neighbours_empty,
       by rw [hfr]; exact hq.neighbours_failed_zero, by rw [hfr]; exact hq.neighbours_used_zero,
       by rw [hfr]; exact hq.own_assigned, by rw [hfr]; exact hq.owed_len_zero,
       by rw [hfr]; exact hq.owed_up_no_unreach⟩, Top.places_header_extra_inv hx hhdr⟩, trivial⟩
  deferred := fun {_ _ msU} ⟨hq, hx⟩ _ hdef =>
    have heq : _ = _ := Library.ok_inj (hdef.symm.trans (LinkEffect.deferred_eq placesMem _ _))
    have h1 := hq.advance msU
    ⟨⟨by rw [heq]; exact ⟨h1.medium_ip, h1.neighbours_empty, h1.neighbours_failed_zero,
      h1.neighbours_used_zero, h1.own_assigned, h1.owed_len_zero, h1.owed_up_no_unreach⟩,
      Top.places_deferred_extra_inv hx hdef⟩, trivial⟩
  wrap := fun ⟨hq, hx⟩ _ hwrap =>
    have hweq := LinkEffect.wrap_bare placesMem hq.medium_ip _ _ _
    have hl : _ = _ := (Library.ok_pair_inj (hwrap.symm.trans hweq)).1
    ⟨hl ▸ ⟨hq, hx⟩, trivial⟩
  later_resolving := fun ⟨hq, _⟩ hhdr =>
    False.elim ((places_header_bare_ip_no_later hq.medium_ip hhdr).1 rfl)
  never_failed := fun {_ l1 _ _ _} ⟨hq, hx⟩ hhdr _ hrf => by
    have hfr := LinkEffect.header_frame placesMem hhdr
    have hq1 : Link.PlacesBareIpQuiet l1 :=
      ⟨by rw [hfr]; exact hq.medium_ip, by rw [hfr]; exact hq.neighbours_empty,
       by rw [hfr]; exact hq.neighbours_failed_zero, by rw [hfr]; exact hq.neighbours_used_zero,
       by rw [hfr]; exact hq.own_assigned, by rw [hfr]; exact hq.owed_len_zero,
       by rw [hfr]; exact hq.owed_up_no_unreach⟩
    have hx1 := Top.places_header_extra_inv hx hhdr
    exact absurd (Library.ok_inj (hrf.symm.trans (places_resolution_failed_bare_ip_false hx1 hq1 _))) (by decide)
  prepare_emit := Or.inl fun _ _ => trivial

private def ethServePolicy (ms : Nat) (hms_lt : ms + 5000 < U64.max) : LinkServePolicy ms where
  Ready := Link.EthServeReady ms
  Pres := Link.EthServeStepPres
  WaitOk := fun l addr asked t =>
    (asked = true ∧ Link.EthHopPending l addr) ∨ (asked = false ∧ ms < msOf t + 1000)
  pres_refl := Link.ethServeStepPres_refl
  pres_trans := Link.ethServeStepPres_trans
  waitOk_mono := fun hp h => h.elim (fun ⟨ha, he⟩ => Or.inl ⟨ha, hp _ he⟩) Or.inr
  unblocked := fun hr hunb => (Link.places_ethServe_unblocked hr hunb).1
  advance := fun hr hms hadv =>
    let ⟨hr', hp', _⟩ := Link.places_ethServe_advance hr hms (by omega) hadv; ⟨hr', hp'⟩
  header := fun hr hhdr =>
    let ⟨hr', hp', _⟩ := Link.places_ethServe_header hr hhdr; ⟨hr', hp'⟩
  deferred := fun hr hms hdef => Link.places_ethServe_deferred hr hms hdef
  wrap := fun hr hms hwrap => Link.places_ethServe_wrap hr hms (by omega) hwrap
  later_resolving := fun hr hhdr =>
    let ⟨hr1, _, _⟩ := Link.places_ethServe_header hr hhdr
    let ⟨hv4, hv6⟩ := Link.places_header_later_has_source hr.1 hr.2.2.2.2.2 hhdr
    ⟨fun hres _ => Or.inl ⟨rfl, Link.places_resolving_true_to_pending hr1.1 hr1.2.2.2.1 hv4 hv6 hres⟩,
     fun hms hwant =>
       let ⟨hr2, hp2, had2, hsot2⟩ := Link.places_ethServe_want hr1 hms hwant
       ⟨hr2, hp2, fun hres _ => Or.inl ⟨rfl, Link.places_resolving_true_to_pending hr2.1 hr2.2.2.2.1
         (fun a ha => had2.symm ▸ hv4 a ha) (fun a ha => hsot2 (hv6 a ha)) hres⟩⟩⟩
  never_failed := fun _ _ hlt _ => Or.inr ⟨rfl, hlt⟩
  prepare_emit := Or.inr fun hr hms hprep =>
    let ⟨hr1, hp1⟩ := Link.places_ethServe_prepare hr hms hprep
    ⟨hr1, hp1, fun own ho sub _ {_} hsub hemit => by
      obtain ⟨o0, l0', hprep0, _, _, _, hemit0⟩ := Link.places_prepare_emit_bridge _ _ hr.1 hr.2.1
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hprep.symm.trans hprep0)
      obtain ⟨l2', _, hemit0', hi2, _, _⟩ := hemit0 own ho sub hsub
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj (hemit.symm.trans hemit0')
      exact Link.places_ethServe_emit hr1 hi2 hms (by omega) hemit⟩

/-! ## 2. Shared `Router.poll` phase decomposition up to `poll_loop2` -/

private theorem poll_phases_to_loop2 {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {rule : rules.Rule R} {driver : fictionet_stack.device.Device D}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn Link.PlacesLinkRel
      (Link.placesModeOpts (fun _ => .normal)))
    (hmodes : PollModeBridge Link.PlacesLinkRel (Link.placesModeOpts (fun _ => .normal)))
    {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
    {p : Usize} {used : interface.Used (Recorded D)}
    (hrel : PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel s v)
    (hrun : router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after)
    (hrel' : PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel after v')
    (hu : ((portsIn after.table.ports)[p.val]?).bind (·.used) = some used)
    (hnoref : ¬ (refusalsAt (portsIn s.table.ports) p.val < refusalsAt (portsIn after.table.ports) p.val)) :
    ∃ (sp : Slice (interface.Port (Recorded D))) (s4 : router.Router Ports Routes Slots R)
      (v4 : View R) (u4 : interface.Used (Recorded D)) (set4 : PortSet),
      router.Router.poll_loop2 portRoom routeRoom slotRoom rule (recording driver) s4 (Slice.len sp) 0#usize = ok after ∧
      PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel s4 v4 ∧
      s4.table.now.micros.val.toNat / 1000 = v4.ms ∧ v4.ms + 5000 < U64.max ∧
      v'.ms = v4.ms ∧ p.val < (Slice.len sp).val ∧
      refusalsAt (portsIn after.table.ports) p.val = refusalsAt (portsIn s4.table.ports) p.val ∧
      ((portsIn s4.table.ports)[p.val]?).bind (·.used) = some u4 ∧
      Link.PlacesLinkStateRel p.val set4 v4 u4.link ∧
      PortLinkReady v4.ms u4.link ∧ Link.LinkUpCleanPoll v4.ms u4.link ∧
      (used.link.medium = .Ip → u4.link.medium = .Ip) ∧
      (used.link.medium = .Ethernet → u4.link.medium = .Ethernet) := by
  have hc := henv.link_contract
  have hpass_snap := fun q ks => passStepContract_of_env hPorts hRoutes hSlots (rule := rule) (driver := driver) ⟨hmodes.snap_contract q ks⟩
  have hpass_backed := passStepContract_of_env hPorts hRoutes hSlots (rule := rule) (driver := driver) ⟨hmodes.backed_contract⟩
  unfold router.Router.poll at hrun
  obtain ⟨s1, hfree, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨s2, hadv, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨sp, hsp, h3⟩ := Library.bind_ok_inv h2; obtain ⟨s3, hl0, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨s4, hl1, hl2⟩ := Library.bind_ok_inv h4
  let v0 : View R := { v with written := none }
  have hrel0 : CoreViewRel portsIn routesIn slotsIn PollOwnRel { s with is_lent := false } v0 :=
    ⟨hrel.core.ports_rel, hrel.core.routes_eq, hrel.core.now_eq, hrel.core.expiry_le, hrel.core.rule_eq,
     hrel.core.id_eq, hrel.core.host_limit, hrel.core.at_hand_lt, hrel.core.queue_rel, rfl⟩
  have hcore1 : CoreViewRel portsIn routesIn slotsIn PollOwnRel s1 v0 :=
    (free_read_preserves portRoom routeRoom slotRoom hSlots PollOwnRel rule (recording driver) hrel0 hfree).2
  have hs1_table : s1.table = s.table := by
    obtain ⟨q', hfr0, _, _⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule (recording driver)
      { s with is_lent := false } (fun at_ hat0 => by
        obtain ⟨_, _, _, hqrel⟩ := hrel.core.queue_rel
        obtain ⟨q', hgb, _, _, _, _⟩ := queueViewRel_free_read hSlots s.queue at_ (hat0 ▸ hqrel); exact ⟨q', hgb⟩)
    rw [Library.ok_inj (hfree.symm.trans hfr0)]
  have hready0 := pollWaitingReady_congr (v1 := v) (v2 := v0) rfl rfl (fun _ _ => rfl) rfl hrel.waiting_ready
  have hbase0 := pollSlotsBaseReady_congr (v1 := v) (v2 := v0) rfl rfl (fun _ _ => rfl) rfl hrel.slots_base_ready
  obtain ⟨held2, hsub2, hmeta2, hlimEq2, hlim2, hcore2, hready2, hbase2⟩ :=
    advance_poll_preserves portRoom routeRoom slotRoom hPorts rule driver hRoutes hSlots now rfl hcore1 hready0 hbase0 hadv
  rw [hs1_table] at hmeta2 hlimEq2 hlim2
  have hlinks_at : Link.PortsLinkRel Link.PlacesLinkRel (fun u => u.link) (portsIn s.table.ports) (v0.at now) :=
    fun q u_q set_q hu_q hat_q =>
      Link.placesLinkRel_at now (Link.portsLinkRel_of_frame hc hrel.links (fun q' => Link.portViewEq_with_written q' v none) q u_q set_q hu_q
        (by unfold View.At at hat_q ⊢; rw [view_at_ports] at hat_q; exact hat_q))
  have hnow_ge : v.now.micros.val ≤ (v0.at now).now.micros.val := view_at_now_ge_left v0 now
  have hms_le : msOf v.now ≤ msOf (v0.at now).now := by have := hrel.now_nonneg; unfold msOf; omega
  have hrel2 : PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel s2 { v0.at now with held := held2 } :=
    ⟨hcore2, Link.portsLinkRel_of_frame hc (Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hlinks_at hmeta2)
       (fun q => Link.portViewEq_with_held_sublist q (v0.at now) (by rw [view_at_held]; exact hsub2)),
     by have : (v0.at now).lookups = v.lookups := by unfold View.at; split <;> rfl
        rw [this]; exact hrel.lookups_nodup,
     le_trans hrel.now_nonneg hnow_ge,
     pollPortsV4Unicast_of_ports_eq (view_at_ports v0 now).symm hrel.ports_v4_unicast,
     by rw [hlim2, view_at_told]; exact pollPortLimits_of_limitEq hrel.port_limits hlimEq2 hms_le, hready2, hbase2⟩
  have hwr2 : ({ v0.at now with held := held2 } : View R).written = none := by show (v0.at now).written = none; unfold View.at; split <;> rfl
  have hlent2 : s2.is_lent = false := by have hw := hrel2.core.written_rel; rw [hwr2] at hw; exact hw
  obtain ⟨v3, _, hq3⟩ := poll_loop0_moves portRoom routeRoom slotRoom hPorts rule driver hc hmodes hpass_snap (Slice.len sp)
    ((Slice.len sp).val - (0#usize).val) s2 s3 { v0.at now with held := held2 } 0#usize rfl hlent2 hwr2 hrel2 hl0
  obtain ⟨sp0, hsp0, hspv⟩ := hPorts.all s2.table.ports; obtain rfl := Library.ok_inj (hsp.symm.trans hsp0)
  have hsp_len : (Slice.len sp).val = (portsIn s2.table.ports).length := by rw [Slice.len_val, Slice.length, hspv]
  obtain ⟨hup3, hready3, hzero3⟩ := poll_loop0_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver hRoutes hSlots (fun h => ⟨h.1, h.2.2.2⟩) hsp_len hrel2 hq3.rel hl0
  have hwr3 : v3.written = none := (movesPerm_preserves_static hq3.moves).2.2.2.trans hwr2
  have hlent3 : s3.is_lent = false := by have hw := hq3.rel.core.written_rel; rw [hwr3] at hw; exact hw
  have hpr4 := pollRun_of_backed hmodes (poll_loop1_moves portRoom routeRoom slotRoom hPorts rule driver hmodes.backed_contract hSlots hpass_backed hmodes.backed_canArrive (Slice.len sp)
    ((Slice.len sp).val - (0#usize).val) s3 s4 v3 0#usize rfl hlent3 hwr3
    (pollStateRel_map_links (fun q u set hu _ hl => hmodes.to_backed_zero q set v3 u.link (hzero3 q u hu) hl) hq3.rel)
    (fun q u hu => ⟨hready3 q u hu, hup3 q u hu⟩) hl1)
  obtain ⟨v4, _, _, hst4⟩ := hpr4 (fun _ => [])
  have hrel4 := hst4.rel
  have hms4_eq : s4.table.now.micros.val.toNat / 1000 = v4.ms := by
    rw [hrel4.core.now_eq]; unfold View.ms msOf; have := hrel4.now_nonneg; omega
  have hms4_lt : v4.ms + 5000 < U64.max := by
    rw [← hms4_eq]
    have hb := s4.table.now.micros.hBounds; simp only [IScalarTy.numBits] at hb
    have hu64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    omega
  have hup4_and_ready4 : PortsLinkPred (fun l => PortLinkReady v4.ms l ∧ Link.LinkUpCleanPoll v4.ms l) (portsIn s4.table.ports) := by
    have hv4_ms_eq : v4.ms = v3.ms := by unfold View.ms msOf; rw [(movesPerm_preserves_static hst4.moves).2.2.1]
    have hnow3 : s3.table.now.micros.val.toNat / 1000 = v3.ms := by
      rw [hq3.rel.core.now_eq]; unfold View.ms msOf; have := hq3.rel.now_nonneg; omega
    have hup4 := poll_loop1_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver (Slice.len sp)
      _ s3 s4 0#usize rfl hnow3 (fun q u hu => ⟨hready3 q u hu, hup3 q u hu⟩) hl1
    rw [hv4_ms_eq]; exact hup4.2
  have hm_pre : PortsRefusalsMono (portsIn s.table.ports) (portsIn s4.table.ports) :=
    portsRefusalsMono_trans (portsRefusalsMono_of_onlyMeta hmeta2)
      (portsRefusalsMono_trans (poll_loop0_refusalsMono portRoom routeRoom slotRoom hPorts rule driver (Slice.len sp) _ s2 s3 0#usize rfl hl0)
        (poll_loop1_refusalsMono portRoom routeRoom slotRoom hPorts rule driver (Slice.len sp) _ s3 s4 0#usize rfl hl1))
  obtain ⟨hm2, hnow_l2, _, _⟩ := poll_loop2_refusals_and_prepare portRoom routeRoom slotRoom hPorts rule driver (Slice.len sp) _ s4 after 0#usize rfl hl2
  have href_eq : refusalsAt (portsIn after.table.ports) p.val = refusalsAt (portsIn s4.table.ports) p.val := by
    have h1 := refusalsAt_le_of_mono hm_pre p.val; have h2 := refusalsAt_le_of_mono hm2 p.val; omega
  have hp_lt : p.val < (Slice.len sp).val := by
    have hlt_a : p.val < (portsIn after.table.ports).length := by
      cases hg : (portsIn after.table.ports)[p.val]? with | none => rw [hg] at hu; cases hu | some _ => exact (List.getElem?_eq_some_iff.mp hg).1
    have hlen_eq : (portsIn after.table.ports).length = (portsIn s2.table.ports).length := hm2.1.trans (hm_pre.1.trans hmeta2.1.symm)
    omega
  obtain ⟨u4, hu4⟩ : ∃ u4, ((portsIn s4.table.ports)[p.val]?).bind (·.used) = some u4 := by
    have hr := hm2.2 p.val
    cases a1 : (portsIn s4.table.ports)[p.val]? <;> cases a2 : (portsIn after.table.ports)[p.val]? <;> simp only [a1, a2] at hr hu
    · cases hu
    · cases hr
    · cases hr
    · rename_i p1 p2; rcases p1 with ⟨o1⟩; rcases p2 with ⟨o2⟩
      cases o1 <;> cases o2 <;> simp only [Option.bind_some] at hr hu
      · cases hu
      · cases hr
      · cases hu
      · exact ⟨_, rfl⟩
  obtain ⟨set4, hat4, _⟩ := Ways.portsAddrsRel_at_of_used (corePortsRel_to_portsAddrsRel hrel4.core.ports_rel) hu4
  have hrel4_p := (hrel4.links p.val u4 set4 hu4 hat4).1
  have hwr4 : v4.written = none := (movesPerm_preserves_static hst4.moves).2.2.2.trans hwr3
  have hlent4 : s4.is_lent = false := by have hw := hrel4.core.written_rel; rw [hwr4] at hw; exact hw
  have hwait := sendWaitingContract_of_env hPorts hSlots henv
  obtain ⟨v5, _, hq5⟩ := poll_loop2_moves portRoom routeRoom slotRoom hPorts rule driver hc hwait hmodes.upClean_to_sendGuard (Slice.len sp)
    ((Slice.len sp).val - (0#usize).val) s4 after v4 0#usize rfl hlent4 hwr4 hrel4 hup4_and_ready4 hl2
  have hv5_ports : v5.ports = v4.ports := (movesPerm_preserves_static hq5.moves).1
  have hrel5_p := (hq5.rel.links p.val used set4 hu (by unfold View.At at hat4 ⊢; rw [hv5_ports]; exact hat4)).1
  have hv'_ms : v'.ms = v4.ms := by unfold View.ms msOf; rw [← hrel'.core.now_eq, hnow_l2, hrel4.core.now_eq]
  have h4p := hup4_and_ready4 p.val u4 hu4
  refine ⟨sp, s4, v4, u4, set4, hl2, hrel4, hms4_eq, hms4_lt, hv'_ms, hp_lt, href_eq, hu4, hrel4_p, h4p.1, h4p.2, ?_, ?_⟩
  · intro hmed
    rcases hrel5_p.medium_eq with ⟨_, hs⟩ | ⟨he, _⟩
    · rcases hrel4_p.medium_eq with ⟨hi, _⟩ | ⟨_, hs4, _⟩
      · exact hi
      · rw [hs] at hs4; cases hs4
    · rw [hmed] at he; cases he
  · intro hmed
    rcases hrel5_p.medium_eq with ⟨hip, _⟩ | ⟨_, hs, _⟩
    · rw [hmed] at hip; cases hip
    · rcases hrel4_p.medium_eq with ⟨_, hs4⟩ | ⟨he4, _⟩
      · rw [hs] at hs4; cases hs4
      · exact he4

/-! ## 3. Top-level bare-IP and Ethernet waiting-packet postconditions -/

/-- Across `Router.poll`, no packet remains waiting for an active bare-IP
(`Medium.Ip`) port whose device refusal count did not increase. -/
theorem places_kept_bare_ip_absent {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {rule : rules.Rule R} {driver : fictionet_stack.device.Device D}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn Link.PlacesLinkRel
      (Link.placesModeOpts (fun _ => .normal)))
    (hmodes : PollModeBridge Link.PlacesLinkRel (Link.placesModeOpts (fun _ => .normal)))
    {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
    {k : Kept} {stop : Octets} {found : rules.Hop} {p : Usize} {ip : fictionet_core.addresses.Address}
    {gone : Nat} {asked : Bool} {used : interface.Used (Recorded D)} {set : PortSet}
    (hrel : PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel s v)
    (hrun : router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after)
    (hrel' : PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel after v')
    (hk : k ∈ v'.held) (hst : k.stage = .waits stop found (.Port p ip) gone asked)
    (hu : ((portsIn after.table.ports)[p.val]?).bind (·.used) = some used)
    (_hat : v'.At p.val set) (hmed : used.link.medium = .Ip)
    (hnoref : ¬ (refusalsAt (portsIn s.table.ports) p.val < refusalsAt (portsIn after.table.ports) p.val)) :
    False := by
  obtain ⟨sp, s4, v4, u4, _, hl2, hrel4, hms4_eq, _, _, hp_lt, href_eq, hu4, hrel4_p, _, _, hu4_ip, _⟩ :=
    poll_phases_to_loop2 hPorts hRoutes hSlots henv hmodes hrel hrun hrel' hu hnoref
  obtain ⟨w4, f4, _, hqrel4⟩ := hrel4.core.queue_rel
  obtain ⟨w', _, hv', _, hpol'⟩ :=
    poll_loop2_policy portRoom routeRoom slotRoom hPorts hSlots rule driver (bareIpServePolicy v4.ms) (Slice.len sp) p
      _ s4 after 0#usize w4 f4 rfl hms4_eq (hrel4.core.now_eq ▸ hrel4.now_nonneg) hqrel4.valid hl2
  obtain ⟨_, _, hall⟩ := hpol' (Nat.zero_le _) hp_lt href_eq u4 hu4 ⟨hrel4_p.bare_quiet (hu4_ip hmed), hrel4_p.extra⟩
  obtain ⟨wa, _, _, hqrel'⟩ := hrel'.core.queue_rel
  have hweq : wa = w' := queue_chain_unique hqrel'.valid.wait_chain hv'.wait_chain
  rw [hqrel'.held_eq, hweq] at hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  have hilt := Queue.chain_lt hv'.wait_chain i hi
  rw [slotAtKept_of_lt hilt] at hst; simp only [slotKept] at hst
  exact hall i hi hilt ip (Stage.waits.inj hst).2.2.1

/-- Across `Router.poll`, every packet still waiting for an active unrefused
Ethernet port `p` is either backed by a live pending lookup on `used.link`
(with `asked = true`, and `0 < used.link.addresses_len.val` for IPv4), or
waits unasked within one second of its arrival time (`asked = false` and
`v'.ms < msOf k.time + 1000`). -/
theorem places_kept_eth_waiting_post {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {rule : rules.Rule R} {driver : fictionet_stack.device.Device D}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn Link.PlacesLinkRel
      (Link.placesModeOpts (fun _ => .normal)))
    (hmodes : PollModeBridge Link.PlacesLinkRel (Link.placesModeOpts (fun _ => .normal)))
    {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
    {k : Kept} {stop : Octets} {found : rules.Hop} {p : Usize} {ip : fictionet_core.addresses.Address}
    {gone : Nat} {asked : Bool} {used : interface.Used (Recorded D)}
    (hrel : PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel s v)
    (hrun : router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after)
    (hrel' : PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel after v')
    (hk : k ∈ v'.held) (hst : k.stage = .waits stop found (.Port p ip) gone asked)
    (hu : ((portsIn after.table.ports)[p.val]?).bind (·.used) = some used)
    (hmed : used.link.medium = .Ethernet)
    (hnoref : ¬ (refusalsAt (portsIn s.table.ports) p.val < refusalsAt (portsIn after.table.ports) p.val)) :
    (asked = true ∧
      match ip with
      | .V4 ip4 => 0 < used.link.addresses_len.val ∧ Link.IsPendingOnLink p.val used.link (p.val, ip4.val)
      | .V6 ip6 => Link.IsPendingOnLink p.val used.link (p.val, ip6.val)) ∨
    (asked = false ∧ v'.ms < msOf k.time + 1000) := by
  obtain ⟨sp, s4, v4, u4, _, hl2, hrel4, hms4_eq, hms4_lt, hv'_ms, hp_lt, href_eq, hu4, hrel4_p, hready4, hup4, _, hu4_eth⟩ :=
    poll_phases_to_loop2 hPorts hRoutes hSlots henv hmodes hrel hrun hrel' hu hnoref
  have he4 := hu4_eth hmed
  have hru4 : Link.EthServeReady v4.ms u4.link :=
    ⟨hready4.1, hready4.2.1, hup4, (hrel4_p.coh he4).hint_coherent, hready4.2.2,
      fun j hj o hg => ⟨((hrel4_p.own_inv he4).v6_valid j hj o hg).1,
        (hrel4_p.own_inv he4).tentative_non_anycast j hj o hg⟩⟩
  obtain ⟨w4, f4, _, hqrel4⟩ := hrel4.core.queue_rel
  obtain ⟨w', _, hv', _, hpol'⟩ :=
    poll_loop2_policy portRoom routeRoom slotRoom hPorts hSlots rule driver (ethServePolicy v4.ms hms4_lt) (Slice.len sp) p
      _ s4 after 0#usize w4 f4 rfl hms4_eq (hrel4.core.now_eq ▸ hrel4.now_nonneg) hqrel4.valid hl2
  obtain ⟨uf, huf, hallf⟩ := hpol' (Nat.zero_le _) hp_lt href_eq u4 hu4 hru4
  rw [hu] at huf; obtain rfl := Option.some.inj huf
  obtain ⟨wa, _, _, hqrel'⟩ := hrel'.core.queue_rel
  have hweq : wa = w' := queue_chain_unique hqrel'.valid.wait_chain hv'.wait_chain
  rw [hqrel'.held_eq, hweq] at hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  have hilt := Queue.chain_lt hv'.wait_chain i hi
  have hst' := hst
  rw [slotAtKept_of_lt hilt] at hst'; simp only [slotKept] at hst'
  obtain ⟨_, _, hhop_eq, _, hask_eq⟩ := Stage.waits.inj hst'
  rcases hallf i hi hilt ip hhop_eq with ⟨hask, hp⟩ | ⟨hnask, hlt_t⟩
  · left
    refine ⟨hask_eq.symm.trans hask, ?_⟩
    cases ip with
    | V4 ip4 => exact Link.ethHopPending_v4_to_pending hp
    | V6 ip6 => exact Link.ethHopPending_v6_to_pending hp
  · right
    refine ⟨hask_eq.symm.trans hnask, ?_⟩
    rw [slotAtKept_of_lt hilt]; exact hv'_ms ▸ hlt_t

end RouterProofs.Contained.Top
