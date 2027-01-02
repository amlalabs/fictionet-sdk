import RouterProofs.Effect.Interface.Setup
import RouterProofs.Effect.Interface.PlacesPull
import RouterProofs.Effect.Interface.PlacesBroadcasts
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Constants
import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Unblocked
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.OweUp
import LinkLayer.Effect.Discovery.OweParameters
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.Wrap
import LinkLayer.Effect.Wake
import CoreProofs.Lemmas.Counted

/-! # Router `RouterLink` link invariant, frame, and settling lemmas

Defines `PlacesLinkInv` for `RouterLink` links, establishes it on
`Link::new` and `Port::new`, proves preservation across `RouterLink` link
and `Used` operations, provides the unconditional `Used::unanswered` frame
lemma, and proves `PlacesLinkSettled` facts for `Link::deferred`,
`Link::pull`, `Link::prepare`, and `Link::wake`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

/-- Structural invariant for a router port's `RouterLink` link state. -/
structure PlacesLinkInv (s : PlacesLink) : Prop where
  device_mtu_min : 68 ≤ s.device_mtu.val
  device_mtu_max : s.device_mtu.val ≤ 65535
  unreachable_pos : 0 < s.unreachable_ms.val
  addresses_len_le : s.addresses_len.val ≤ 4
  broadcasts_cap_eq : s.broadcasts_capacity = 4#usize
  broadcasts_len_le : s.broadcasts_len.val ≤ 4
  neighbours_used_le : s.neighbours_used.val ≤ 8
  owed_start_lt : s.owed_start.val < 8
  owed_len_le : s.owed_len.val ≤ 8
  owed_up_start_lt : s.owed_up_start.val < 32
  owed_up_len_le : s.owed_up_len.val ≤ 32
  upward_notices_eq : s.upward_notices = 16#usize
  own_len_le : s.nd.own_len.val ≤ 8
  router_next_lt : s.nd.router_next.val < 2
  dest_next_lt : s.nd.dest_next.val < 8
  retrans_pos : 0 < s.nd.retrans_ms.val
  routers_empty : ∀ j < 2, (s.nd.routers.val[j]?).map (·.address) = some 0#u128
  router_told_zero : s.nd.router_told = 0#u128
  random_ok : LinkEffect.Nd.StreamOk s.nd.random
  nonces_ok : LinkEffect.Nd.StreamOk s.nd.nonces

/-- Settled state of a `RouterLink` link at millisecond `ms`. -/
structure PlacesLinkSettled (ms : Nat) (s : PlacesLink) : Prop where
  now_eq : s.now.val = ms
  now_lt_max : ms < U64.max - 1
  owed_up_zero : s.owed_up_len.val = 0
  ready_or_deferred :
    LinkEffect.deferredAt s.deferred s.now = true ∨
      (s.owed_len.val = 0 ∧ ms < s.arp_due.val ∧ ms < s.due.val)

/-- A `RouterLink` link constructed by `Link::new` with `places::CONFIG` satisfies
`PlacesLinkInv`. -/
theorem places_link_new_inv (arenas : PlacesArenas) (medium : Medium)
    (address : Std.Array U8 6#usize) (sources : Sources) (mtu : U32) {link : PlacesLink}
    (h : Link.new Places.placesMem Places.routerConfig arenas medium address sources mtu =
      ok (some link)) :
    PlacesLinkInv link ∧ link.medium = medium ∧ link.device_mtu = mtu ∧
      link.now = 0#u64 ∧ link.owed_len = 0#usize ∧ link.owed_up_len = 0#usize := by
  have hrun := LinkEffect.link_new_to_run Places.placesMem Places.routerConfig arenas medium address
    sources mtu (some link) h
  cases hrun with
  | created _ _ hhold hmin hmax _ hnd _ _ _ _ hfields =>
    obtain ⟨w, hw⟩ := LinkEffect.nd_new_to_run Places.placesMem sources.nd sources.dad
      arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 mtu _ hnd
    have hmut := hw.routersMut
    change Array.Insts.CoreConvertAsMutSlice.as_mut arenas.routers6 = ok (w.routersSlice, w.routersBack) at hmut
    rw [LinkLayerState.array_as_mut_eq] at hmut
    obtain ⟨hslice, hback⟩ := Library.ok_pair_inj hmut
    obtain ⟨r1, hr1, _, hr1v⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
        nd.NO_ROUTER6 (LinkLayerState.router6_clone_eq _))
    have hfill := hw.routersFill
    rw [← hslice, hr1] at hfill
    obtain rfl := Library.ok_inj hfill
    simp only [Slice.length, Array.val_to_slice, arenas.routers6.property] at hr1v
    have hrv : (w.routersBack w.routersFilled).val = List.replicate 2 nd.NO_ROUTER6 := by
      rw [← hback]
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hr1v]; simp)]
      simpa using hr1v
    have hno_r6 : nd.NO_ROUTER6.address = 0#u128 := by simp [LinkEffect.no_router6_eq]
    have hretrans : 0 < nd.RETRANS_TIMER_MS.val := by unfold nd.RETRANS_TIMER_MS; decide
    have hcfg_addr : Places.routerConfig.addresses = 4#usize := by
      simp [Places.routerConfig, memory.Config.DEFAULT, ADDRESSES]
    have hcfg_up : Places.routerConfig.upward_notices = 16#usize := by
      simp [Places.routerConfig, memory.Config.DEFAULT, OWED_UP]
    obtain ⟨rnd0, hrnd0, hrnd0Ok⟩ := LinkEffect.Nd.into_stream_spec sources.nd
    have hreq0 : w.stream = rnd0 := Library.ok_inj (hw.intoStream.symm.trans hrnd0)
    obtain ⟨_, rnd1, hsamp, hsampRun⟩ := LinkEffect.Nd.sample_from_spec rnd0 nd.REACHABLE_TIME_MS
      (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.numBits, UScalarTy.numBits]) hrnd0Ok
    have hreq1 : w.nextStream = rnd1 :=
      (Library.ok_pair_inj ((hreq0 ▸ hw.sampleCall).symm.trans hsamp)).2
    obtain ⟨non0, hnon0, hnon0Ok⟩ := LinkEffect.Nd.dad_into_stream_spec sources.dad
    have hneq0 : w.nonceStream = non0 := Library.ok_inj (hw.dadIntoStream.symm.trans hnon0)
    refine ⟨{
      device_mtu_min := by rw [hfields.deviceMtuEq]; exact hmin
      device_mtu_max := by rw [hfields.deviceMtuEq]; exact hmax
      unreachable_pos := by rw [hfields.unreachableMsEq]; exact hhold
      addresses_len_le := by rw [hfields.addressesLenEq]; decide
      broadcasts_cap_eq := by rw [hfields.broadcastsCapacityEq, hcfg_addr]
      broadcasts_len_le := by rw [hfields.broadcastsLenEq]; decide
      neighbours_used_le := by rw [hfields.neighboursUsedEq]; decide
      owed_start_lt := by rw [hfields.owedStartEq]; decide
      owed_len_le := by rw [hfields.owedLenEq]; decide
      owed_up_start_lt := by rw [hfields.owedUpStartEq]; decide
      owed_up_len_le := by rw [hfields.owedUpLenEq]; decide
      upward_notices_eq := by rw [hfields.upwardNoticesEq, hcfg_up]
      own_len_le := by rw [hfields.ndEq, hw.ownLenEq]; decide
      router_next_lt := by rw [hfields.ndEq, hw.routerNextEq]; decide
      dest_next_lt := by rw [hfields.ndEq, hw.destNextEq]; decide
      retrans_pos := by rw [hfields.ndEq, hw.retransEq]; exact hretrans
      routers_empty := by
        intro j hj
        rw [hfields.ndEq, hw.routersEq, hrv, List.getElem?_replicate]
        simp only [hj, ↓reduceIte, Option.map_some, hno_r6]
      router_told_zero := by rw [hfields.ndEq, hw.routerToldEq]
      random_ok := by rw [hfields.ndEq, hw.randomEq, hreq1]; exact hsampRun.ok
      nonces_ok := by rw [hfields.ndEq, hw.noncesEq, hneq0]; exact hnon0Ok
    }, hfields.mediumEq, hfields.deviceMtuEq, hfields.nowEq, hfields.owedLenEq, hfields.owedUpLenEq⟩

/-- `Link::advance` preserves `PlacesLinkInv`. -/
theorem places_advance_inv {s s' : PlacesLink} {now : U64}
    (hinv : PlacesLinkInv s) (h : Link.advance Places.placesMem s now = ok s') :
    PlacesLinkInv s' := by
  rw [LinkEffect.advance_eq] at h
  obtain rfl := Library.ok_inj h
  unfold LinkEffect.advancedLink
  exact { hinv with device_mtu_min := hinv.device_mtu_min }

/-- `Link::deferred` preserves `PlacesLinkInv`. -/
theorem places_deferred_inv {s s' : PlacesLink} {now : U64}
    (hinv : PlacesLinkInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Places.placesMem s now =
      ok s') :
    PlacesLinkInv s' := by
  rw [LinkEffect.deferred_eq] at h
  obtain rfl := Library.ok_inj h
  unfold LinkEffect.markDeferred LinkEffect.advancedLink
  exact { hinv with device_mtu_min := hinv.device_mtu_min }

/-- `Link::unblocked` preserves `PlacesLinkInv`. -/
theorem places_unblocked_inv {s s' : PlacesLink}
    (hinv : PlacesLinkInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked Places.placesMem s =
      ok s') :
    PlacesLinkInv s' := by
  rw [LinkEffect.unblocked_eq] at h
  obtain rfl := Library.ok_inj h
  exact { hinv with device_mtu_min := hinv.device_mtu_min }

/-- `Link::queue_up` preserves `PlacesLinkInv` whenever `limit ≤ 32`. -/
theorem places_queue_up_inv {s s' : PlacesLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (hinv : PlacesLinkInv s) (hlim : limit.val ≤ 32)
    (h : Link.queue_up Places.placesMem s item limit = ok (b, s')) :
    PlacesLinkInv s' := by
  cases (LinkEffect.queue_up_effect Places.placesMem s item limit b s').mp h with
  | full => exact hinv
  | queued room _ _ _ _ count =>
    exact { hinv with owed_up_len_le := by dsimp only; omega }

/-- `Link::owe_up` preserves `PlacesLinkInv`. -/
theorem places_owe_up_inv {s s' : PlacesLink} {item : OwedUp} {b : Bool}
    (hinv : PlacesLinkInv s) (h : Link.owe_up Places.placesMem s item = ok (b, s')) :
    PlacesLinkInv s' := by
  have hlim : s.upward_notices.val ≤ 32 := by rw [hinv.upward_notices_eq]; decide
  exact places_queue_up_inv hinv hlim ((LinkEffect.owe_up_run Places.placesMem).mp h)

/-- `discovery::Link::owe_parameters` preserves `PlacesLinkInv` when `default_router` is `0`
and `owed_up` has room below `upward_notices`. -/
theorem places_owe_parameters_inv {s s' : PlacesLink}
    (hinv : PlacesLinkInv s)
    (hroom : s.owed_up_len.val < s.upward_notices.val)
    (hzero : ∀ r, nd.Nd.default_router Places.placesMem s.nd = ok r → r = 0#u128)
    (h : discovery.Link.owe_parameters Places.placesMem s = ok s') :
    PlacesLinkInv s' := by
  cases (LinkEffect.owe_parameters_effect Places.placesMem s s').mp h with
  | full _ hfull => omega
  | @told p _ hread hq =>
    have hq' := places_queue_up_inv hinv (by rw [hinv.upward_notices_eq]; decide)
      ((LinkEffect.queue_up_effect Places.placesMem _ _ _ _ _).mpr hq)
    have hprouter : p.router = 0#u128 := by
      unfold discovery.Link.parameters at hread
      obtain ⟨r, hr, hok⟩ := Library.bind_ok_inv hread
      obtain rfl := Library.ok_inj hok
      exact hzero r hr
    exact { hq' with router_told_zero := hprouter }

private theorem trim_loop_le {rows : Slice Neighbour} {i iFinal : Usize}
    (r : LinkEffect.TrimNeighboursLoopRun rows i iFinal) : iFinal.val ≤ i.val := by
  induction r with
  | zero => exact Nat.le_refl _
  | stopNonEmpty => exact Nat.le_refl _
  | stopCooldown => exact Nat.le_refl _
  | step _ hsub _ _ _ _ ih =>
    have hval := Library.sub_val hsub
    omega

private theorem set_bcasts_loop_inv {cur final : PlacesLink} {at_ : Usize}
    (r : LinkEffect.SetIpv4BroadcastsLoopRun Places.placesMem cur at_ final)
    (hinv : PlacesLinkInv cur) : PlacesLinkInv final := by
  induction r with
  | done => exact hinv
  | clear _ hforgot _ _ _ hforget _ _ _ _ ih =>
    rw [LinkEffect.forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    rw [hforgot.frame] at ih
    exact ih { hinv with device_mtu_min := hinv.device_mtu_min }
  | keep _ hforgot _ _ _ _ _ ih =>
    rw [hforgot.frame] at ih
    exact ih { hinv with device_mtu_min := hinv.device_mtu_min }

/-- `Link::set_ipv4_broadcasts` preserves `PlacesLinkInv`. -/
theorem places_set_ipv4_broadcasts_inv {s s' : PlacesLink} {broadcasts : Slice U32}
    (hinv : PlacesLinkInv s)
    (h : Link.set_ipv4_broadcasts Places.placesMem s broadcasts = ok s') :
    PlacesLinkInv s' := by
  obtain ⟨w, hw⟩ := LinkEffect.set_ipv4_broadcasts_to_run Places.placesMem s broadcasts s' h
  obtain ⟨_, _, hcopy, _, hfin, _, _, _⟩ :=
    LinkEffect.set_ipv4_broadcasts_loop0_spec s.broadcasts_capacity broadcasts w.places 0#usize
  rw [hw.copyRun] at hcopy
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcopy
  have hblen : w.broadcastsLen.val ≤ 4 := by
    have hcap : s.broadcasts_capacity.val = 4 := by rw [hinv.broadcasts_cap_eq]; rfl
    have h0 : (0#usize : Usize).val = 0 := rfl
    omega
  have hmid : PlacesLinkInv
      { s with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen } :=
    { hinv with broadcasts_len_le := hblen }
  have hloop := set_bcasts_loop_inv hw.loopRun hmid
  have htrim := (LinkEffect.trim_neighbours_effect Places.placesMem w.afterLoop w.afterTrim).mp hw.trimCall
  rw [hw.outEq]
  generalize w.afterTrim = afterTrim at htrim ⊢
  cases htrim with
  | ok _ htr =>
    have hle := trim_loop_le htr
    exact { hloop with neighbours_used_le := Nat.le_trans hle hloop.neighbours_used_le }

/-- `Link::fail_due_arp_loop` preserves `PlacesLinkInv`. -/
theorem places_fail_due_arp_loop_inv (now : U64) :
    ∀ (s : PlacesLink) (k : Usize),
      Counted.OkThen (Link.fail_due_arp_loop Places.placesMem s now k)
        (fun s' => PlacesLinkInv s → PlacesLinkInv s') := by
  apply Link.fail_due_arp_loop.fixpoint_induct
    (motive := fun f => ∀ (s : PlacesLink) (k : Usize),
      Counted.OkThen (f s k) (fun s' => PlacesLinkInv s → PlacesLinkInv s'))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih s k
    rw [Counted.okThen_iff]
    intro s' hrun hinv
    dsimp only at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨next, hstep, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨k1, _, hrun⟩ := Library.bind_ok_inv hrun
      have hnext : PlacesLinkInv next := by
        split at hstep
        · split at hstep
          · obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
            split at hstep
            · split at hstep
              · obtain ⟨_, hcap, hstep⟩ := Library.bind_ok_inv hstep
                rw [places_up_capacity_eq] at hcap
                obtain rfl := Library.ok_inj hcap
                obtain ⟨⟨_, queued⟩, hqu, hstep⟩ := Library.bind_ok_inv hstep
                simp only [Std.uncurry_apply_pair] at hstep
                have hqinv := places_queue_up_inv hinv (by decide) hqu
                split at hstep
                · obtain ⟨⟨_, _⟩, _, hstep⟩ := Library.bind_ok_inv hstep
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨⟨_, _⟩, _, hstep⟩ := Library.bind_ok_inv hstep
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
                  obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep
                  obtain rfl := Library.ok_inj hstep
                  exact { hqinv with device_mtu_min := hqinv.device_mtu_min }
                · obtain rfl := Library.ok_inj hstep
                  exact hqinv
              · obtain rfl := Library.ok_inj hstep; exact hinv
            · obtain rfl := Library.ok_inj hstep; exact hinv
          · obtain rfl := Library.ok_inj hstep; exact hinv
        · obtain rfl := Library.ok_inj hstep; exact hinv
      exact (Counted.okThen_iff _ _).mp (ih next k1) s' hrun hnext
    · obtain rfl := Library.ok_inj hrun
      exact hinv

/-- `Link::fail_due_arp` preserves `PlacesLinkInv`. -/
theorem places_fail_due_arp_inv {s s' : PlacesLink} {now : U64}
    (hinv : PlacesLinkInv s) (h : Link.fail_due_arp Places.placesMem s now = ok s') :
    PlacesLinkInv s' :=
  (Counted.okThen_iff _ _).mp (places_fail_due_arp_loop_inv now s 0#usize) s' h hinv

/-- `Link::request_header` preserves `PlacesLinkInv`. -/
theorem places_request_header_inv {s s' : PlacesLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (hinv : PlacesLinkInv s) (h : Link.request_header Places.placesMem s = ok (o, s')) :
    PlacesLinkInv s' := by
  cases (LinkEffect.request_header_effect Places.placesMem s o s').mp h with
  | early => exact hinv
  | scanned _ hfail hscan =>
    have h1 := places_fail_due_arp_inv hinv hfail
    rw [hscan.frame]
    exact { h1 with device_mtu_min := h1.device_mtu_min }

/-- `Link::prepare` preserves `PlacesLinkInv`, given preservation of `timers` and `prune_owed`. -/
theorem places_prepare_inv {s s' : PlacesLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (hinv : PlacesLinkInv s)
    (htimers : ∀ l t l', PlacesLinkInv l →
      discovery.Link.timers Places.placesMem l t = ok l' → PlacesLinkInv l')
    (hprune : ∀ l t l', PlacesLinkInv l →
      discovery.Link.prune_owed Places.placesMem l t = ok l' → PlacesLinkInv l')
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Places.placesMem s now =
      ok (o, s')) :
    PlacesLinkInv s' := by
  have hsettle : ∀ {s1 s2 s3}, LinkEffect.PrepareSettle Places.placesMem s now s1 s2 s3 →
      PlacesLinkInv s3 := by
    intro s1 s2 s3 hs
    have h1 := places_advance_inv hinv hs.advance
    have h2 : PlacesLinkInv s2 := by
      cases hs.timers with
      | early => exact h1
      | due _ ht => exact htimers s1 s1.now s2 h1 ht
    cases hs.prune with
    | empty => exact h2
    | owed _ hp => exact hprune s2 s1.now s3 h2 hp
  have harp : ∀ {t : U64} {l l' : PlacesLink} {header}, LinkEffect.PrepareArp Places.placesMem t l header l' →
      PlacesLinkInv l → PlacesLinkInv l' := by
    intro _ _ _ _ arp h3
    cases arp with
    | quiet => exact h3
    | request _ hreq => exact places_request_header_inv h3 hreq
  have hask : ∀ {l l' : PlacesLink} {header}, LinkEffect.PrepareAsk Places.placesMem l header l' →
      PlacesLinkInv l → PlacesLinkInv l' := by
    intro _ _ _ ask h3
    cases ask with
    | nd => exact h3
    | due _ _ _ _ arp => exact harp arp { h3 with device_mtu_min := h3.device_mtu_min }
    | idle _ arp => exact harp arp h3
  cases LinkEffect.prepare_to_run Places.placesMem s now o s' h with
  | asks hs _ ask => exact hask ask (hsettle hs)
  | owed hs _ ask => exact hask ask (hsettle hs)
  | rest hs _ ask => exact hask ask (hsettle hs)
  | held hs _ hheld =>
    have h3 := hsettle hs
    cases hheld <;> exact { h3 with device_mtu_min := h3.device_mtu_min }

/-- `Link::pull` preserves `PlacesLinkInv`, given preservation of `timers` and `owe_parameters`. -/
theorem places_pull_inv {s s' : PlacesLink} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (hinv : PlacesLinkInv s)
    (htimers : ∀ l t l', PlacesLinkInv l →
      discovery.Link.timers Places.placesMem l t = ok l' → PlacesLinkInv l')
    (howe : ∀ l l', PlacesLinkInv l → l.owed_up_len.val < l.upward_notices.val →
      discovery.Link.owe_parameters Places.placesMem l = ok l' → PlacesLinkInv l')
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Places.placesMem s now = ok (p, s')) :
    PlacesLinkInv s' := by
  by_cases hq : LinkEffect.Quiet s now
  · rw [places_pull_quiet s now hq] at h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    exact hinv
  · rw [LinkEffect.pull_busy Places.placesMem hq] at h
    have hsw : ∀ {timed swept}, LinkEffect.Swept Places.placesMem s now timed swept →
        PlacesLinkInv swept := by
      intro timed swept hs
      have h1 : PlacesLinkInv (LinkEffect.advancedLink s now) := by
        unfold LinkEffect.advancedLink
        exact { hinv with device_mtu_min := hinv.device_mtu_min }
      have h2 : PlacesLinkInv timed := by
        have ht := hs.timers
        split at ht
        · exact htimers _ _ timed h1 ht
        · obtain rfl := Library.ok_inj ht; exact h1
      have ha := hs.arp
      split at ha
      · exact places_fail_due_arp_inv h2 ha
      · obtain rfl := Library.ok_inj ha; exact h2
    cases (LinkEffect.pull_owed_effect Places.placesMem s now p s').mp h with
    | nothing passes _ => exact hsw passes
    | @up _ swept _ _ _ _ start len passes _ _ hcap hnext hcount hretry =>
      have hswInv := hsw passes
      rw [places_up_capacity_eq] at hcap
      obtain rfl := Library.ok_inj hcap
      have hstart_lt : start.val < 32 := by
        unfold after at hnext
        obtain ⟨_, _, hnext⟩ := Library.bind_ok_inv hnext
        split at hnext
        · obtain rfl := Library.ok_inj hnext; scalar_tac
        · obtain rfl := Library.ok_inj hnext; decide
      have hpop : PlacesLinkInv { swept with owed_up_start := start, owed_up_len := len } :=
        { hswInv with
          owed_up_start_lt := hstart_lt
          owed_up_len_le := by dsimp only; have := hswInv.owed_up_len_le; omega }
      cases hmed : swept.medium with
      | Ip =>
        rw [LinkEffect.retryAfterPop_bare Places.placesMem
          (popped := { swept with owed_up_start := start, owed_up_len := len }) hmed rfl] at hretry
        obtain rfl := Library.ok_inj hretry; exact hpop
      | Ethernet =>
        rw [LinkEffect.retryAfterPop_ethernet Places.placesMem
          (popped := { swept with owed_up_start := start, owed_up_len := len }) hmed rfl] at hretry
        split at hretry
        · rename_i hfull
          have hroom : ({ swept with owed_up_start := start, owed_up_len := len } : PlacesLink).owed_up_len.val <
              ({ swept with owed_up_start := start, owed_up_len := len } : PlacesLink).upward_notices.val := by
            change len.val < swept.upward_notices.val
            rw [← hfull]
            omega
          obtain ⟨_, _, hretry⟩ := Library.bind_ok_inv hretry
          split at hretry
          · exact howe _ s' hpop hroom hretry
          · obtain rfl := Library.ok_inj hretry; exact hpop
        · obtain rfl := Library.ok_inj hretry; exact hpop

/-- `Link::destination_for_send` modifies only `neighbour_hint`. -/
theorem places_destination_for_send_frame {s s' : PlacesLink}
    {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (h : Link.destination_for_send Places.placesMem s hop = ok (o, s')) :
    s' = { s with neighbour_hint := s'.neighbour_hint } := by
  unfold Link.destination_for_send at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨_, hrem, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    unfold Link.remember_neighbour at hrem
    obtain ⟨_, _, hrem⟩ := Library.bind_ok_inv hrem
    obtain ⟨_, _, hrem⟩ := Library.bind_ok_inv hrem
    obtain rfl := Library.ok_inj hrem
    rfl
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    rfl

/-- `Link::wrap` preserves `PlacesLinkInv`, given preservation of `discovery::Link::sending6`. -/
theorem places_wrap_inv {s s' : PlacesLink} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (hinv : PlacesLinkInv s)
    (hsending6 : ∀ l t hop dst l', PlacesLinkInv l →
      discovery.Link.sending6 Places.placesMem l t hop dst = ok l' → PlacesLinkInv l')
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Places.placesMem s now
      request out = ok (s', out')) :
    PlacesLinkInv s' := by
  cases LinkEffect.wrap_to_run Places.placesMem h with
  | bare => exact hinv
  | unknown _ hasked =>
    rw [places_destination_for_send_frame hasked]
    exact { hinv with device_mtu_min := hinv.device_mtu_min }
  | @resolved _ next _ _ _ hasked hwrote =>
    have hnext : PlacesLinkInv next := by
      rw [places_destination_for_send_frame hasked]
      exact { hinv with device_mtu_min := hinv.device_mtu_min }
    unfold Link.wrap_resolved at hwrote
    obtain ⟨⟨m, _⟩, _, hwrote⟩ := Library.bind_ok_inv hwrote
    simp only [Std.uncurry_apply_pair] at hwrote
    have hnextm : PlacesLinkInv { next with medium := m } :=
      { hnext with device_mtu_min := hnext.device_mtu_min }
    split at hwrote
    · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hwrote; exact hnextm
    · cases hnh : request.next_hop with
      | V4 _ =>
        rw [hnh] at hwrote
        dsimp only at hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hwrote
        exact hnextm
      | V6 _ =>
        rw [hnh] at hwrote
        dsimp only at hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨s1, hwrap6, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hwrote
        unfold Link.wrapping6 at hwrap6
        obtain ⟨s2, hadv, hwrap6⟩ := Library.bind_ok_inv hwrap6
        obtain ⟨dst, _, hwrap6⟩ := Library.bind_ok_inv hwrap6
        exact hsending6 s2 s2.now _ dst _ (places_advance_inv hnextm hadv) hwrap6

end RouterProofs.Effect.Interface
