import RouterProofs.Top.BridgePollInv
import RouterProofs.Effect.Router.Config
import RouterProofs.Effect.Router.HostDevice

/-! # Full `ReachableInv` over `PollReachInv` and `RouterSizedInv`

Lifts `RouterBaseInv` + `RouterSizedInv` preservation for the non-poll,
non-send public calls together with `stepPreserves_poll_pollReachInv` and
`stepPreserves_send_pollReachInv` into `Top.ReachableInv` over `PollReachInv`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Places (placesMem)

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

/-- Non-poll, non-send `RouterBaseInv` and size preservation obligations
(discharged by Bridge 1's `Top/BridgeInvSimple.lean`). -/
structure NonPollBasePreserves : Prop where
  made_new : ∀ {ports routes program made taken},
    MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      ports routes program (some made) taken →
    RouterBaseInv portsIn slotsIn slots made ∧
    (portsIn made.table.ports).length = ports.length ∧
    (routesIn made.table.routes).length = routes.length
  at_mut_val : ∀ (sl : Slice (Port (Recorded D))) (p : Usize)
    (cur : Option (Used (Recorded D)))
    (at_back : Option (Used (Recorded D)) → Slice (Port (Recorded D))),
    interface.at_mut sl p = ok (cur, at_back) →
    ∀ next : Option (Used (Recorded D)),
      (at_back next).val[p.val]? =
        (sl.val[p.val]?).map fun port =>
          match port.used with
          | none => ⟨none⟩
          | some u => ⟨some (next.getD u)⟩
  release_eq_free_read : ∀ (s : router.Router Ports Routes Slots R),
    router.Router.Insts.Fictionet_stackDeviceDevice.release
      portRoom routeRoom slotRoom rule (recording driver) s =
    router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s
  set_port : ∀ {s after : router.Router Ports Routes Slots R} {p : Usize} {new : NewPort D}
    {port : Port (Recorded D)} {steps more : Nat} {res : Answer Unit},
    RouterBaseInv portsIn slotsIn slots s →
    PortMade driver new (some port) steps →
    Alone (Counted.router.Router.set_port portRoom routeRoom slotRoom rule · s p port) (res, after) more →
    RouterBaseInv portsIn slotsIn slots after ∧
    (portsIn after.table.ports).length = (portsIn s.table.ports).length ∧
    (routesIn after.table.routes).length = (routesIn s.table.routes).length
  set_ip_addrs : ∀ {s after : router.Router Ports Routes Slots R} {p : Usize}
    {addrs : Slice IpCidr} {steps : Nat} {res : Answer Unit},
    RouterBaseInv portsIn slotsIn slots s →
    Alone (Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule · s p addrs) (res, after) steps →
    RouterBaseInv portsIn slotsIn slots after ∧
    (portsIn after.table.ports).length = (portsIn s.table.ports).length ∧
    (routesIn after.table.routes).length = (routesIn s.table.routes).length
  set_routes : ∀ {s after : router.Router Ports Routes Slots R} {listed : Routes}
    {steps : Nat} {res : Answer Unit},
    RouterBaseInv portsIn slotsIn slots s →
    Alone (Counted.router.Router.set_routes portRoom routeRoom slotRoom rule · s listed) (res, after) steps →
    RouterBaseInv portsIn slotsIn slots after ∧
    (portsIn after.table.ports).length = (portsIn s.table.ports).length ∧
    ((routesIn after.table.routes).length = (routesIn s.table.routes).length ∨
     (routesIn after.table.routes).length = (routesIn listed).length)
  set_rule : ∀ {s after : router.Router Ports Routes Slots R} {program : R} {steps : Nat},
    RouterBaseInv portsIn slotsIn slots s →
    Alone (Counted.router.Router.set_rule portRoom routeRoom slotRoom rule · s program) after steps →
    RouterBaseInv portsIn slotsIn slots after ∧
    (portsIn after.table.ports).length = (portsIn s.table.ports).length ∧
    (routesIn after.table.routes).length = (routesIn s.table.routes).length
  receive : ∀ {s after : router.Router Ports Routes Slots R} {now : Instant}
    {packet : Option (Slice U8)} {steps : Nat},
    RouterBaseInv portsIn slotsIn slots s →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive
      portRoom routeRoom slotRoom rule · s now) (packet, after) steps →
    RouterBaseInv portsIn slotsIn slots after ∧
    (portsIn after.table.ports).length = (portsIn s.table.ports).length ∧
    (routesIn after.table.routes).length = (routesIn s.table.routes).length
  no_room : ∀ {s : router.Router Ports Routes Slots R} {now : Instant}
    {packet : Slice U8} {steps : Nat}
    {back : Option (Slice U8) → router.Router Ports Routes Slots R},
    RouterBaseInv portsIn slotsIn slots s →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule · s now packet.len) (none, back) steps →
    RouterBaseInv portsIn slotsIn slots (back none) ∧
    (portsIn (back none).table.ports).length = (portsIn s.table.ports).length ∧
    (routesIn (back none).table.routes).length = (routesIn s.table.routes).length
  transmit : ∀ {s : router.Router Ports Routes Slots R} {now : Instant}
    {packet lent : Slice U8} {steps : Nat}
    {back : Option (Slice U8) → router.Router Ports Routes Slots R},
    RouterBaseInv portsIn slotsIn slots s →
    lent.len = packet.len →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule · s now packet.len) (some lent, back) steps →
    RouterBaseInv portsIn slotsIn slots (back (some packet)) ∧
    (portsIn (back (some packet)).table.ports).length = (portsIn s.table.ports).length ∧
    (routesIn (back (some packet)).table.routes).length = (routesIn s.table.routes).length

/-! ## 1. `PortMade` initial `link.now` and `limit.tokens` bounds -/

theorem portMade_now_limit (hPlaces : PollPlacesContract)
    {new : NewPort D} {port : Port (Recorded D)} {steps : Nat}
    (hm : PortMade driver new (some port) steps) :
    ∀ u, port.used = some u →
      u.link.now.val = 0 ∧ u.limit.tokens.val ≤ 10 ∧ ExtraSettleInv u.link := by
  generalize ho : (some port : Option (Port (Recorded D))) = o at hm
  cases hm with
  | unused =>
    obtain rfl := Option.some.inj ho
    intro _ h; cases h
  | @used device set addrs result _ _ _ hnew =>
    cases result with
    | Err _ => cases ho
    | Ok port' =>
      obtain rfl := Option.some.inj ho
      have hnat : interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok (.Ok port) :=
        (Counted.interface.Port.new.erase (recording driver) (.new device) set.hardware set.random addrs (.Ok port)).mpr ⟨_, hnew⟩
      intro u hu
      have hexU : ExtraSettleInv u.link := by
        obtain ⟨u0, hu0, hex0⟩ :=
          places_port_new_extra_inv (recording driver) (.new device) set.hardware set.random addrs hnat
        obtain rfl := Option.some.inj (hu0.symm.trans hu)
        exact hex0
      unfold interface.Port.new at hnat
      obtain ⟨caps, _, h1⟩ := Library.bind_ok_inv hnat
      have hfinish : ∀ (med : fictionet_layer_link.Medium) (addr : Array U8 6#usize)
          (hrun : (do
            let b ← fictionet_layer_link.station_allowed med addr
            if b then do
              let device_mtu ← fictionet_stack.device.DeviceCapabilities.ip_mtu caps
              let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from device_mtu
              match r with
              | core.result.Result.Ok mtu =>
                let c ← places.CONFIG
                let a1 ← fictionet_layer_link.memory.ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.router
                let s ← interface.LinkSecrets.into_sources set.random
                let o ← fictionet_layer_link.Link.new placesMem c a1 med addr s mtu
                match o with
                | none => ok (core.result.Result.Err fictionet_router.Error.Device)
                | some link =>
                  let l ← fictionet_layer_ip.icmp.Limit.new
                  let (ok_, used) ← interface.Used.set_ip_addrs
                    { device := Recorded.new device, link, device_mtu, own := fictionet_layer_ip.given.GivenAddrs.NONE,
                      limit := l, counts := Counts.NONE, waiting := 0#usize, wake := core.num.U64.MAX,
                      is_blocked := false, has_more := false } 0#u64 addrs
                  if ok_ then ok (core.result.Result.Ok ({ used := some used } : interface.Port (Recorded D)))
                  else ok (core.result.Result.Err fictionet_router.Error.Address)
              | core.result.Result.Err _ => ok (core.result.Result.Err fictionet_router.Error.Device)
            else ok (core.result.Result.Err fictionet_router.Error.HardwareAddress)) = ok (.Ok port)),
          u.link.now.val = 0 ∧ u.limit.tokens.val ≤ 10 ∧ ExtraSettleInv u.link := by
        intro med addr hrun
        obtain ⟨b, _, r1⟩ := Library.bind_ok_inv hrun
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at r1; cases Library.ok_inj r1
        | true =>
          simp only [↓reduceIte] at r1
          obtain ⟨i, _, r2⟩ := Library.bind_ok_inv r1
          obtain ⟨res, _, r3⟩ := Library.bind_ok_inv r2
          cases res with
          | Err _ => cases Library.ok_inj r3
          | Ok i1 =>
            obtain ⟨c, hc, r4⟩ := Library.bind_ok_inv r3
            obtain ⟨a1, _, r5⟩ := Library.bind_ok_inv r4
            obtain ⟨s, _, r5b⟩ := Library.bind_ok_inv r5
            obtain ⟨o, ho, r6⟩ := Library.bind_ok_inv r5b
            cases o with
            | none => dsimp only at r6; cases Library.ok_inj r6
            | some link =>
              dsimp only at r6
              obtain ⟨l, hl, r7⟩ := Library.bind_ok_inv r6
              obtain ⟨⟨ok_, used⟩, hset, r8⟩ := Library.bind_ok_inv r7
              simp only [Std.uncurry_apply_pair] at r8
              cases ok_ with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at r8; cases Library.ok_inj r8
              | true =>
                simp only [↓reduceIte] at r8
                have hpeq := core.result.Result.Ok.inj (Library.ok_inj r8)
                rw [← hpeq] at hu
                obtain rfl := Option.some.inj hu
                have hcEq : c = Effect.Places.routerConfig := Library.ok_inj (hc.symm.trans Effect.Places.places_config_ok)
                subst hcEq
                obtain ⟨_, _, _, hnow0, _, _⟩ := Effect.Interface.places_link_new_inv a1 med addr s i1 ho
                have hlim0 : l.tokens.val ≤ 10 := by
                  have : l = { tokens := fictionet_layer_ip.icmp.BURST, last := 0#u64 } :=
                    (Library.ok_inj hl).symm
                  rw [this]; unfold fictionet_layer_ip.icmp.BURST; decide
                obtain ⟨hnow1, hlim1⟩ := hPlaces.set_ip_addrs_now_limit _ used 0#u64 addrs true
                  (by rw [hnow0]) hset
                exact ⟨by change used.link.now.val ≤ 0 at hnow1; omega, by rw [hlim1]; exact hlim0, hexU⟩
      cases hcm : caps.medium with
      | Ethernet =>
        rw [hcm] at h1; dsimp only at h1
        cases hhw : set.hardware with
        | Ip => rw [hhw] at h1; dsimp only at h1; cases Library.ok_inj h1
        | Ethernet a => rw [hhw] at h1; dsimp only at h1; exact hfinish .Ethernet a h1
      | Ip =>
        rw [hcm] at h1; dsimp only at h1
        cases hhw : set.hardware with
        | Ethernet _ => rw [hhw] at h1; dsimp only at h1; cases Library.ok_inj h1
        | Ip => rw [hhw] at h1; dsimp only at h1; exact hfinish .Ip (Array.repeat 6#usize 0#u8) h1

theorem portsMade_now_limit (hPlaces : PollPlacesContract) :
    ∀ {news : List (NewPort D)} {ps : List (Port (Recorded D))} {steps : Nat},
      PortsMade driver news (some ps) steps →
      ∀ p ∈ ps, ∀ u, p.used = some u →
        u.link.now.val = 0 ∧ u.limit.tokens.val ≤ 10 ∧ ExtraSettleInv u.link := by
  intro news ps steps hm
  generalize ho : some ps = o at hm
  induction hm generalizing ps with
  | none =>
    obtain rfl := Option.some.inj ho.symm
    intro _ hp; cases hp
  | @next new others port ports first rest hone hmore ih =>
    cases port with
    | none => cases ho
    | some p0 =>
      cases ports with
      | none => cases ho
      | some ps0 =>
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at ho
        subst ho
        intro p hp u hu
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact portMade_now_limit driver hPlaces hone u hu
        · exact ih rfl p hmem u hu

/-! ## 2. Extra `PollReachInv` fields preserved by queue-dropping operations -/

/-- Queue-valid + extra `PollReachInv` fields independent of `PortsInv`. -/
structure ExtraPollInv (s : router.Router Ports Routes Slots R) : Prop where
  slots_len : (slotsIn s.queue.slots).length = (slotsIn slots).length
  queue_valid : ∃ waiting free, Queue.Valid slotsIn s.queue s.read_by_net waiting free
  waiting_valid : ∀ waiting free, Queue.Valid slotsIn s.queue s.read_by_net waiting free →
    ∀ i ∈ waiting, ∀ (h : i < (slotsIn s.queue.slots).length),
      WaitingSlotValid ((slotsIn s.queue.slots)[i]'h)
  link_now_le : ∀ p ∈ portsIn s.table.ports, ∀ used, p.used = some used →
    used.link.now.val ≤ s.table.now.micros.val.toNat / 1000
  host_limit_le : s.table.limit.tokens.val ≤ 10
  port_limit_le : ∀ p ∈ portsIn s.table.ports, ∀ used, p.used = some used →
    used.limit.tokens.val ≤ 10
  extra_link : ∀ p ∈ portsIn s.table.ports, ∀ used, p.used = some used →
    ExtraSettleInv used.link

theorem extraPollInv_of_reach {s : router.Router Ports Routes Slots R}
    (h : PollReachInv portsIn slotsIn slots s) : ExtraPollInv portsIn slotsIn slots s :=
  ⟨h.base.slots_len, let ⟨w, f, hv, _⟩ := h.base.queue_valid; ⟨w, f, hv⟩,
   h.waiting_valid, h.link_now_le, h.host_limit_le, h.port_limit_le, h.extra_link⟩

theorem extraPollInv_port_mut (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} {port : Usize}
    {o : Option (Used (Recorded D))} {back : Option (Used (Recorded D)) → table.Table Ports Routes}
    (hpm : table.Table.port_mut portRoom routeRoom s.table port = ok (o, back))
    (next : Option (Used (Recorded D)))
    (hex : ExtraPollInv portsIn slotsIn slots s)
    (hnext : ∀ u, next = some u →
      u.link.now.val ≤ s.table.now.micros.val.toNat / 1000 ∧ u.limit.tokens.val ≤ 10 ∧
      ExtraSettleInv u.link) :
    ExtraPollInv portsIn slotsIn slots { s with table := back next } := by
  obtain ⟨sl, all_back, cur, at_back, _, hslVal, hat_ok, hpm2, hpm_back⟩ :=
    Table.port_mut_spec hPorts routeRoom s.table port (fun sl' => by
      obtain ⟨c, b, hok, hf⟩ := poll_at_mut_frame_ok sl' port; exact ⟨c, b, hok, hf.1⟩)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm2)
  obtain ⟨_, _, hok1, _, hrest1⟩ := Effect.Interface.at_mut_ok sl port
  have hbEq := (Library.ok_pair_inj (hat_ok.symm.trans hok1)).2
  have hmem : ∀ q ∈ portsIn (all_back (at_back next)), ∀ u, q.used = some u →
      u.link.now.val ≤ s.table.now.micros.val.toNat / 1000 ∧ u.limit.tokens.val ≤ 10 ∧
      ExtraSettleInv u.link := by
    intro q hq u hu
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
    rw [(hpm_back next).1, hbEq] at hj
    by_cases hne : j = port.val
    · subst hne
      rw [(hrest1 next).2.1, hslVal] at hj
      cases hg : (portsIn s.table.ports)[port.val]? with
      | none => rw [hg] at hj; cases hj
      | some orig =>
        rw [hg] at hj
        dsimp only [Option.map] at hj
        cases horig : orig.used with
        | none =>
          rw [horig] at hj; dsimp only at hj
          obtain rfl := Option.some.inj hj; cases hu
        | some u0 =>
          rw [horig] at hj; dsimp only at hj
          obtain rfl := Option.some.inj hj
          cases next with
          | none =>
            obtain rfl := Option.some.inj hu.symm
            exact ⟨hex.link_now_le orig (List.mem_of_getElem? hg) u horig,
              hex.port_limit_le orig (List.mem_of_getElem? hg) u horig,
              hex.extra_link orig (List.mem_of_getElem? hg) u horig⟩
          | some u1 => obtain rfl := Option.some.inj hu.symm; exact hnext u rfl
    · rw [(hrest1 next).2.2 j hne, hslVal] at hj
      exact ⟨hex.link_now_le q (List.mem_of_getElem? hj) u hu,
        hex.port_limit_le q (List.mem_of_getElem? hj) u hu,
        hex.extra_link q (List.mem_of_getElem? hj) u hu⟩
  exact ⟨hex.slots_len, hex.queue_valid, hex.waiting_valid, fun q hq u hu => (hmem q hq u hu).1,
    hex.host_limit_le, fun q hq u hu => (hmem q hq u hu).2.1, fun q hq u hu => (hmem q hq u hu).2.2⟩

private theorem extraPollInv_port_mut_update (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : ExtraPollInv portsIn slotsIn slots s) :
    ∃ (o : Option (Used (Recorded D)))
      (back : Option (Used (Recorded D)) → table.Table Ports Routes),
      table.Table.port_mut portRoom routeRoom s.table port = ok (o, back) ∧
      (o = none → ExtraPollInv portsIn slotsIn slots { s with table := back none }) ∧
      (∀ u, o = some u →
        u.link.now.val ≤ s.table.now.micros.val.toNat / 1000 ∧ u.limit.tokens.val ≤ 10 ∧
        ExtraSettleInv u.link ∧
        ∀ u' : Used (Recorded D),
          u'.link.now.val ≤ s.table.now.micros.val.toNat / 1000 → u'.limit.tokens.val ≤ 10 →
          ExtraSettleInv u'.link →
          ExtraPollInv portsIn slotsIn slots { s with table := back (some u') }) := by
  obtain ⟨sl, all_back, cur, at_back, _, hslVal, hat_ok, hpm, _⟩ :=
    Table.port_mut_spec hPorts routeRoom s.table port (fun sl' => by
      obtain ⟨c, b, hok, hf⟩ := poll_at_mut_frame_ok sl' port; exact ⟨c, b, hok, hf.1⟩)
  refine ⟨cur, fun o' => { s.table with ports := all_back (at_back o') }, hpm,
    fun _ => extraPollInv_port_mut portRoom routeRoom portsIn slotsIn slots hPorts hpm none hs (fun _ hc => by cases hc),
    fun u hu => ?_⟩
  obtain ⟨_, _, hok1, hc1, _⟩ := Effect.Interface.at_mut_ok sl port
  have h1' : some u = ((portsIn s.table.ports)[port.val]?).bind (·.used) := by
    rw [← hu, (Library.ok_pair_inj (hat_ok.symm.trans hok1)).1, hc1, hslVal]
  have ⟨prt, hpmem, hpused⟩ : ∃ prt ∈ portsIn s.table.ports, prt.used = some u := by
    cases hg : (portsIn s.table.ports)[port.val]? with
    | none => rw [hg] at h1'; cases h1'
    | some prt => rw [hg, Option.bind_some] at h1'; exact ⟨prt, List.mem_of_getElem? hg, h1'.symm⟩
  exact ⟨hs.link_now_le prt hpmem u hpused, hs.port_limit_le prt hpmem u hpused, hs.extra_link prt hpmem u hpused,
    fun u' hnow hlim hex =>
      extraPollInv_port_mut portRoom routeRoom portsIn slotsIn slots hPorts hpm (some u') hs (fun _ h => by
        obtain rfl := Option.some.inj h; exact ⟨hnow, hlim, hex⟩)⟩

private theorem table_count_extra_ok (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin) (end_ : table.End)
    (hs : ExtraPollInv portsIn slotsIn slots s) :
    ∃ t', table.Table.count portRoom routeRoom s.table from_ end_ = ok t' ∧
      ExtraPollInv portsIn slotsIn slots { s with table := t' } := by
  unfold table.Table.count
  cases from_ with
  | Host => exact ⟨s.table, rfl, hs⟩
  | Port port =>
    dsimp only
    obtain ⟨o, back, hpm, hnone, hsome⟩ :=
      extraPollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
    rw [hpm, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨back none, rfl, hnone rfl⟩
    | some used =>
      obtain ⟨hnow, hlim, hex, hupd⟩ := hsome used rfl
      cases end_ <;>
        (dsimp only
         simp only [Std.bind_ok, Std.uncurry_apply_pair]
         obtain ⟨nxt, hadd, _⟩ := Table.add_one_spec _
         rw [hadd, Std.bind_ok]
         exact ⟨_, rfl, hupd _ hnow hlim hex⟩)

private theorem table_one_goes_extra_ok (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin)
    (hs : ExtraPollInv portsIn slotsIn slots s) :
    ∃ t', table.Table.one_goes portRoom routeRoom s.table from_ = ok t' ∧
      ExtraPollInv portsIn slotsIn slots { s with table := t' } := by
  obtain ⟨n, hn⟩ := Table.waiting_spec hPorts routeRoom s.table from_
    (fun sl p => let ⟨m, hm, _⟩ := Effect.Interface.waiting_ok sl p; ⟨m, hm⟩)
  unfold table.Table.one_goes table.Table.set_waiting
  rw [hn, Std.bind_ok, Std.lift, Std.bind_ok]
  cases from_ with
  | Host =>
    exact ⟨_, rfl, ⟨hs.slots_len, hs.queue_valid, hs.waiting_valid, hs.link_now_le,
      hs.host_limit_le, hs.port_limit_le, hs.extra_link⟩⟩
  | Port port =>
    dsimp only
    obtain ⟨o, back, hpm, hnone, hsome⟩ :=
      extraPollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
    rw [hpm, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨back none, rfl, hnone rfl⟩
    | some used =>
      obtain ⟨hnow, hlim, hex, hupd⟩ := hsome used rfl
      exact ⟨_, rfl, hupd _ hnow hlim hex⟩

private theorem extraQueueStepContract (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {nSlots : Usize} (hn : nSlots.val = (slotsIn slots).length) :
    Effect.Router.QueueStepContract portRoom routeRoom slotRoom rule (recording driver)
      (ExtraPollInv portsIn slotsIn slots) (ValidPlace slotsIn) nSlots where
  len s hs := by
    obtain ⟨m, hm, hmv⟩ := Queue.len_spec hSlots s.queue
    have heq : m = nSlots := UScalar.eq_of_val_eq (by rw [hmv, hs.slots_len, hn])
    rwa [heq] at hm
  first s hs := by
    obtain ⟨waiting, free, hv⟩ := hs.queue_valid
    rw [Queue.first_spec hSlots s.queue]
    refine ⟨_, rfl, fun p hp => ?_⟩
    by_cases hlt : s.queue.first.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      obtain ⟨suf, hwait, _⟩ := poll_chain_cons_of_lt hv.wait_chain hlt
      have hend : (slotsIn s.queue.slots).length ≤ queue.END.val := by
        have hmax := Room.length_le_max hSlots s.queue.slots
        have hE : queue.END.val = Usize.max := by unfold queue.END core.num.Usize.MAX; rfl
        omega
      refine ⟨waiting, free, suf, hv, ?_⟩
      rw [hwait]
      exact Queue.PlaceIn.head (place := ⟨queue.END, s.queue.first⟩) (suf := suf) hend
    · simp only [hlt, ↓reduceIte] at hp; cases hp
  slot s place _ hvp := by
    obtain ⟨_, _, _, hv, hpin⟩ := hvp
    exact ⟨_, Queue.slot_spec hSlots s.queue place.at (Queue.chain_lt hv.wait_chain _ (poll_placeIn_at_mem hpin))⟩
  after s place _ hvp := by
    obtain ⟨waiting, free, waiting', hv, hpin⟩ := hvp
    have hat := Queue.chain_lt hv.wait_chain _ (poll_placeIn_at_mem hpin)
    rw [Queue.after_spec hSlots s.queue place hat]
    refine ⟨_, rfl, fun p hp => ?_⟩
    set nxt := ((slotsIn s.queue.slots)[place.at.val]'hat).next
    by_cases hlt : nxt.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      cases hpin with
      | head _ =>
        have ⟨_, hcn⟩ := poll_chain_split_after (pre := []) (a := place.at.val) hv.wait_chain
        obtain ⟨suf2, hsuf, _⟩ := poll_chain_cons_of_lt hcn hlt
        refine ⟨place.at.val :: waiting', free, [] ++ place.at.val :: suf2, hv, ?_⟩
        rw [hsuf]
        exact Queue.PlaceIn.after (pre := []) (suf := suf2) (place := ⟨place.at, nxt⟩) hat rfl
      | @after pre suf _ _ _ =>
        have hrew : pre ++ place.before.val :: place.at.val :: suf =
            (pre ++ [place.before.val]) ++ place.at.val :: suf := by simp [List.append_assoc]
        have ⟨_, hcn⟩ := poll_chain_split_after (hrew ▸ hv.wait_chain)
        obtain ⟨suf2, hsuf, _⟩ := poll_chain_cons_of_lt hcn hlt
        refine ⟨pre ++ place.before.val :: place.at.val :: suf, free,
          (pre ++ [place.before.val]) ++ place.at.val :: suf2, hv, ?_⟩
        rw [hrew, hsuf]
        exact Queue.PlaceIn.after (pre := pre ++ [place.before.val]) (suf := suf2) (place := ⟨place.at, nxt⟩) hat rfl
    · simp only [hlt, ↓reduceIte] at hp; cases hp
  drop_for s place end_ hs hvp := by
    obtain ⟨w2, f2, waiting', hv2, hpin2⟩ := hvp
    have hat_mem2 := poll_placeIn_at_mem hpin2
    have hat_lt := Queue.chain_lt hv2.wait_chain _ hat_mem2
    have hslot := Queue.slot_spec hSlots s.queue place.at hat_lt
    set sl := (slotsIn s.queue.slots)[place.at.val]'hat_lt
    have hcntStep : ∃ t0, (if sl.held.is_made then ok s.table else table.Table.count portRoom routeRoom s.table sl.origin end_) = ok t0 ∧
        ExtraPollInv portsIn slotsIn slots { s with table := t0 } := by
      cases sl.held.is_made with
      | true => exact ⟨s.table, by simp, hs⟩
      | false =>
        obtain ⟨t0, hcnt, hs0⟩ :=
          table_count_extra_ok portRoom routeRoom portsIn slotsIn slots hPorts sl.origin end_ hs
        exact ⟨t0, by simp [hcnt], hs0⟩
    obtain ⟨t0, ht0Eq, hs0⟩ := hcntStep
    obtain ⟨t1, hgoes, hs1⟩ :=
      table_one_goes_extra_ok portRoom routeRoom portsIn slotsIn slots hPorts (s := { s with table := t0 }) sl.origin hs0
    obtain ⟨out, q1, q2, hrem, hgb, hlen2, hv_after⟩ :=
      Queue.valid_remove_give_back hSlots s.queue s.read_by_net hv2 place waiting' hpin2
    obtain ⟨outR, q1R, hremR, houtR, _, _, _, hlt_bef, hge_bef⟩ := Queue.remove_spec hSlots s.queue place hat_lt
    obtain ⟨hout_eq, hq1_eq⟩ := Library.ok_pair_inj (hrem.symm.trans hremR)
    have hlen1 : (slotsIn q1.slots).length = (slotsIn s.queue.slots).length := by
      rw [hq1_eq]
      by_cases hb : place.before.val < (slotsIn s.queue.slots).length
      · rw [(hlt_bef hb).2, List.length_set]
      · rw [(hge_bef (by omega)).2]
    obtain ⟨q2G, hgbG, hslots2G, hfirst2G, _, _, _⟩ := Queue.give_back_spec hSlots q1 place.at (by omega)
    have hq2_eq : q2 = q2G := Library.ok_inj (hgb.symm.trans hgbG)
    have hdrop : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place end_ =
        ok (out, { s with table := t1, queue := q2 }) := by
      unfold router.Router.drop_for; rw [hslot, Std.bind_ok, ht0Eq, Std.bind_ok]
      exact Effect.Router.drop_packet_ok portRoom routeRoom slotRoom rule (recording driver)
        { s with table := t0 } place hslot hgoes hrem hgb
    have hsub := poll_placeIn_sub hpin2
    have hwv2 : ∀ i ∈ waiting', ∀ (h : i < (slotsIn q2.slots).length), WaitingSlotValid ((slotsIn q2.slots)[i]'h) := by
      intro i hi hlt2
      have hne_at : place.at.val ≠ i := fun eq => hv_after.disjoint_wf i hi (eq ▸ List.mem_cons_self ..)
      have hget2 : (slotsIn q2.slots)[i]'hlt2 = (slotsIn q1.slots)[i]'(by omega) := by
        simp only [hq2_eq, hslots2G]; exact List.getElem_set_ne hne_at (by simpa only [hq2_eq, hslots2G] using hlt2)
      rw [hget2]
      have horig := hs.waiting_valid w2 f2 hv2 i (hsub i hi) (by omega)
      by_cases hb : place.before.val < (slotsIn s.queue.slots).length
      · have hsl1 := hq1_eq.symm ▸ (hlt_bef hb).2
        by_cases heq : place.before.val = i
        · subst i
          have hget1 : (slotsIn q1.slots)[place.before.val]'(by omega) =
              { (slotsIn s.queue.slots)[place.before.val]'hb with
                next := ((slotsIn s.queue.slots)[place.at.val]'hat_lt).next } := by
            simp only [hsl1]; exact List.getElem_set_self (by rw [List.length_set]; exact hb)
          rw [hget1]
          exact ⟨horig.len_pos, horig.len_le_max, horig.v4_valid, horig.v4_hop_v4, horig.non4_sent⟩
        · have hget1 : (slotsIn q1.slots)[i]'(by omega) = (slotsIn s.queue.slots)[i]'(by omega) := by
            simp only [hsl1]; exact List.getElem_set_ne heq (by simpa only [hsl1] using (by omega : i < (slotsIn q1.slots).length))
          rw [hget1]; exact horig
      · have hsl1 := hq1_eq.symm ▸ (hge_bef (by omega)).2
        have hget1 : (slotsIn q1.slots)[i]'(by omega) = (slotsIn s.queue.slots)[i]'(by omega) := by simp only [hsl1]
        rw [hget1]; exact horig
    refine ⟨out, { s with table := t1, queue := q2 }, hdrop,
      ⟨hlen2.trans hs.slots_len, ⟨waiting', place.at.val :: f2, hv_after⟩,
        fun w' _ hv' => poll_chain_det hv'.wait_chain hv_after.wait_chain ▸ hwv2,
        hs1.link_now_le, hs1.host_limit_le, hs1.port_limit_le, hs1.extra_link⟩, fun p hp => ?_⟩
    rw [hout_eq, houtR] at hp
    set nxt := ((slotsIn s.queue.slots)[place.at.val]'hat_lt).next
    by_cases hlt : nxt.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hlt2 : nxt.val < (slotsIn q2.slots).length := by omega
      cases hpin2 with
      | head hbef =>
        have hfirst2 : q2.first = nxt := by rw [hq2_eq, hfirst2G, hq1_eq, (hge_bef hbef).1]
        obtain ⟨suf2, hsuf, _⟩ := poll_chain_cons_of_lt (hfirst2 ▸ hv_after.wait_chain) hlt2
        refine ⟨waiting', place.at.val :: f2, suf2, hv_after, ?_⟩
        dsimp only; rw [hsuf]
        exact Queue.PlaceIn.head (place := ⟨place.before, nxt⟩) (suf := suf2)
          (by show (slotsIn q2.slots).length ≤ place.before.val; omega)
      | @after pre suf _ hbef _ =>
        have hbef1 : place.before.val < (slotsIn q1.slots).length := by omega
        have hbef2 : place.before.val < (slotsIn q2.slots).length := by omega
        have hne : place.at.val ≠ place.before.val := fun eq =>
          hv_after.disjoint_wf place.before.val (by simp) (eq ▸ List.mem_cons_self ..)
        have hlink1 : ((slotsIn q1.slots)[place.before.val]'hbef1).next = nxt := by
          have hsl1 := hq1_eq.symm ▸ (hlt_bef hbef).2
          have hget : (slotsIn q1.slots)[place.before.val]'hbef1 =
              { (slotsIn s.queue.slots)[place.before.val] with next := nxt } := by
            simp only [hsl1]; exact List.getElem_set_self (by rw [List.length_set]; exact hbef)
          rw [hget]
        have hlink2 : ((slotsIn q2.slots)[place.before.val]'hbef2).next = nxt := by
          have hsl2 := hq2_eq.symm ▸ hslots2G
          have hget : (slotsIn q2.slots)[place.before.val]'hbef2 = (slotsIn q1.slots)[place.before.val]'hbef1 := by
            simp only [hsl2]; exact List.getElem_set_ne hne (by simpa only [hsl2] using hbef2)
          rw [hget, hlink1]
        have ⟨_, hcn⟩ := poll_chain_split_after hv_after.wait_chain
        rw [hlink2] at hcn
        obtain ⟨suf2, hsuf, _⟩ := poll_chain_cons_of_lt hcn hlt2
        refine ⟨pre ++ place.before.val :: suf, place.at.val :: f2,
          pre ++ place.before.val :: suf2, hv_after, ?_⟩
        dsimp only; rw [hsuf]
        exact Queue.PlaceIn.after (pre := pre) (suf := suf2) (place := ⟨place.before, nxt⟩) hbef2 hlink2
    · simp only [hlt, ↓reduceIte] at hp; cases hp

theorem drop_changed_extraPollInv (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn) {s after : router.Router Ports Routes Slots R}
    (hex : ExtraPollInv portsIn slotsIn slots s)
    (hdc : router.Router.drop_changed portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    ExtraPollInv portsIn slotsIn slots after := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  obtain ⟨after', hdc', hex'⟩ := Effect.Router.drop_changed_ok portRoom routeRoom slotRoom rule (recording driver)
    (extraQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hlen0)
    (fun s' sl _ => Table.still_finds_ok portRoom routeRoom s'.table sl.origin sl.held
      (table_way_poll_ok portRoom routeRoom portsIn routesIn hPorts hRoutes s'.table sl.origin sl.held.is_made sl.held.stop)
      Effect.Kinds.same_ok)
    s hex
  obtain rfl := Library.ok_inj (hdc.symm.trans hdc')
  exact hex'

theorem empty_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ after, router.Router.empty portRoom routeRoom slotRoom rule (recording driver) s port = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  exact Effect.Router.empty_ok portRoom routeRoom slotRoom rule (recording driver)
    (pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      (numPorts := numPorts) (routes := routes) hPorts hSlots hlen0)
    s port hs

theorem set_rule_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (program : R)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ after, router.Router.set_rule portRoom routeRoom slotRoom rule (recording driver) s program = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hsr : PollInv portsIn slotsIn slots numPorts routes { s with rule := program } :=
    ⟨⟨⟨hs.reach.base.slots_len, hs.reach.base.ports_inv, hs.reach.base.queue_valid⟩,
      hs.reach.waiting_valid, hs.reach.link_now_le, hs.reach.host_limit_le,
      hs.reach.port_limit_le, hs.reach.extra_link⟩, hs.ports_len, hs.routes_eq⟩
  exact Effect.Router.set_rule_ok portRoom routeRoom slotRoom rule (recording driver)
    (pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      (numPorts := numPorts) (routes := routes) hPorts hSlots hlen0)
    s program hs hsr (fun _ h => h)

end PollReach

end RouterProofs.Top
