import RouterProofs.Contained.Top.PollEthInTime
import IpLayer.Top.HostAddresses
import IpLayer.Top.Given.Lists
import IpLayer.Top.Given.Split
import FictionetRouter.Groups.interface_Used_set_ip_addrs
import FictionetRouter.Groups.kinds_may_hold
import RouterProofs.Contained.Link.PlacesLookupInTime

/-! # Concrete top-level containment assembly (`router_contained`)

Specializes `FinalContained.contained_from_passEnv` to the router's concrete
`Places` link state relation and upward-notice credit invariant
(`Link.PlacesLinkRel`), wiring together:
- `configLinkSpec_of_router`, `Link.places_port_new_link` +
  `Link.placesCreditBound_port_new`, and `Link.places_used_set_ip_addrs_link` +
  `Link.placesCreditBound_used_set_ip_addrs` into `PortConfigContract`,
- `Link.placesLinkContainedContract` into `PassEnv` (discharging all bare-IP and
  Ethernet `want`, `arrive`, `prepare`/`emit`, `header`/`wrap`, and clock/deferral
  obligations), and
- `PollInTime.pollInTime_of_bridge` + `PollEthInTime.places_kept_eth_waiting_post`,
  discharging `kept_bare_ip_absent`, `lookup_bare_ip_absent`, all unawaited
  non-pending lookups (via `Link.moves_ends_filter_lookups`), all IPv4 waits and
  lookups (via `Link.places_lookup_v4_pending_in_time`), and all IPv6 waits and
  lookups (both non-tentative and tentative-only) unconditionally. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

private theorem lookup_unique_of_nodup_map {xs : List Lookup}
    (hnodup : (xs.map Lookup.hop).Nodup) {lk1 lk2 : Lookup}
    (h1 : lk1 ∈ xs) (h2 : lk2 ∈ xs) (heq : lk1.hop = lk2.hop) : lk1 = lk2 := by
  induction xs with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨lk2, h2', heq.symm⟩) hnodup.1
    · exact absurd (List.mem_map.mpr ⟨lk1, h1', heq⟩) hnodup.1
    · exact ih hnodup.2 h1' h2'

private theorem array_range_to_val {α : Type} {N : Usize} (a : Std.Array α N) (n : Usize)
    (hn : n.val ≤ N.val) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := n } = ok s ∧
      s.val = a.val.take n.val := by
  have hl : n.val ≤ a.to_slice.length := by simp [a.property]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq, exists_eq_left']
  simp [Array.to_slice, List.slice]

private theorem forall₂_cidrMatch_self {xs : List IpCidr}
    (h : ∀ c ∈ xs, c.length.val ≤ 8 * (Ways.addrOctets c.address).length) :
    List.Forall₂ Ways.CidrMatch xs xs := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons c cs ih =>
    refine List.Forall₂.cons ⟨?_, rfl, h c (List.mem_cons_self ..)⟩
      (ih fun x hx => h x (List.mem_cons_of_mem c hx))
    cases c.address <;> rfl

/-- Acceptance by `kinds.may_hold` on the split IPv4/IPv6 views of `own`
guarantees every CIDR prefix length fits its address family (`PollOwnRel`). -/
theorem pollOwnRel_of_may_hold {own : fictionet_layer_ip.given.GivenAddrs}
    {cidrs : Slice IpCidr} {s4 : Slice fictionet_layer_ip.Cidr4}
    {s6 : Slice fictionet_layer_ip.Cidr6}
    (hlist : own.list = cidrs.val)
    (hs4 : s4.val = IpGiven.fours own.list) (hs6 : s6.val = IpGiven.sixes own.list)
    (hmay : kinds.may_hold s4 s6 = ok true) :
    PollOwnRel own cidrs.val := by
  unfold kinds.may_hold at hmay
  obtain ⟨ans, hans, hiff⟩ := IpLayerTop.addrs_valid_answers _ s4 s6
  obtain rfl := Library.ok_inj (hmay.symm.trans hans)
  have hnot : ¬ ((∃ c ∈ s4.val, IpLayerTop.NotForHosts4 s4.val c) ∨
      ∃ c ∈ s6.val, IpLayerTop.NotForHosts6 c) := fun hbad => by cases hiff.mpr hbad
  unfold PollOwnRel; rw [← hlist]; apply forall₂_cidrMatch_self; intro c hc
  cases haddr : c.address with
  | V4 o =>
    have hmem : ({ address := core.num.U32.from_be_bytes o, «prefix» := c.length } :
        fictionet_layer_ip.Cidr4) ∈ IpGiven.fours own.list := List.mem_filterMap.mpr ⟨c, hc, by simp [haddr]⟩
    have hle : c.length.val ≤ 32 := by by_contra hgt; exact hnot (Or.inl ⟨_, hs4 ▸ hmem, Or.inl (by dsimp only; omega)⟩)
    have hlen : (Ways.addrOctets (.V4 o)).length = 4 := by unfold Ways.addrOctets; exact o.property
    omega
  | V6 o =>
    have hmem : ({ address := core.num.U128.from_be_bytes o, «prefix» := c.length } :
        fictionet_layer_ip.Cidr6) ∈ IpGiven.sixes own.list := List.mem_filterMap.mpr ⟨c, hc, by simp [haddr]⟩
    have hle : c.length.val ≤ 128 := by by_contra hgt; exact hnot (Or.inr ⟨_, hs6 ▸ hmem, Or.inl (by dsimp only; omega)⟩)
    have hlen : (Ways.addrOctets (.V6 o)).length = 16 := by unfold Ways.addrOctets; exact o.property
    omega

private theorem used_replace_own {D : Type} {self after : interface.Used D} {now : U64}
    {own : fictionet_layer_ip.given.GivenAddrs}
    (h : interface.Used.replace self now own = ok after) : after.own = own := by
  unfold interface.Used.replace at h; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; obtain rfl := Library.ok_inj h4; rfl

private theorem used_answer_broadcasts_own {D : Type} {self after : interface.Used D}
    {v4 : Slice fictionet_layer_ip.Cidr4}
    (h : interface.Used.answer_broadcasts self v4 = ok after) : after.own = self.own := by
  unfold interface.Used.answer_broadcasts at h; obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h1
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain rfl := Library.ok_inj h3; rfl

private theorem used_set_ip_addrs_inv {D : Type} {used used1 : interface.Used D} {now : U64}
    {ipAddrs : Slice IpCidr} {ok_ : Bool}
    (h : interface.Used.set_ip_addrs used now ipAddrs = ok (ok_, used1)) :
    (ok_ = false → used1 = used) ∧
    (ok_ = true → ∃ own s4 s6 self1, own.list = ipAddrs.val ∧
      s4.val = IpGiven.fours own.list ∧ s6.val = IpGiven.sixes own.list ∧
      kinds.may_hold s4 s6 = ok true ∧
      interface.Used.replace used now own = ok self1 ∧
      interface.Used.answer_broadcasts self1 s4 = ok used1) := by
  unfold interface.Used.set_ip_addrs at h
  by_cases hgt : 8 < ipAddrs.length
  · rw [(IpGiven.given_addrs_of_spec ipAddrs).1 hgt, bind_ok] at h; dsimp only at h
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; exact ⟨fun _ => rfl, fun ht => by cases ht⟩
  · obtain ⟨own, hown, _, hown_list⟩ := (IpGiven.given_addrs_of_spec ipAddrs).2 (by omega)
    obtain ⟨v4, n4, v6, n6, hsplit, hv4_take, _, _, hv6_take, _, _⟩ := IpGiven.given_addrs_split_spec own
    rw [hown, bind_ok] at h; dsimp only at h; rw [hsplit, bind_ok] at h; simp only [uncurry_apply_pair] at h
    obtain ⟨dis, _, h1⟩ := Library.bind_ok_inv h
    by_cases hbad : ((n4 > fictionet_layer_link.memory.Config.DEFAULT.addresses ||
        n6 > fictionet_layer_link.memory.Config.DEFAULT.addresses6) || (n6 > 0#usize && dis)) = true
    · rw [ite_eq_left hbad] at h1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1; exact ⟨fun _ => rfl, fun ht => by cases ht⟩
    · rw [ite_eq_right hbad] at h1
      have hn4 : n4.val ≤ 8 := by simp only [fictionet_layer_link.memory.Config.DEFAULT, fictionet_layer_link.ADDRESSES] at hbad; scalar_tac
      have hn6 : n6.val ≤ 8 := by simp only [fictionet_layer_link.memory.Config.DEFAULT, fictionet_layer_link.nd.ADDRESSES6] at hbad; scalar_tac
      obtain ⟨s4, hs4, hs4_val⟩ := array_range_to_val v4 n4 hn4; obtain ⟨s6, hs6, hs6_val⟩ := array_range_to_val v6 n6 hn6
      rw [hs4, bind_ok, hs6, bind_ok] at h1; obtain ⟨b1, hb1, h2⟩ := Library.bind_ok_inv h1
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h2; exact ⟨fun _ => rfl, fun ht => by cases ht⟩
      | true =>
        simp only [↓reduceIte] at h2
        obtain ⟨self1, hrep, h3⟩ := Library.bind_ok_inv h2; obtain ⟨self2, hbcast, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h4
        exact ⟨(fun hf => by cases hf), fun _ =>
          ⟨own, s4, s6, self1, hown_list, hs4_val.trans hv4_take, hs6_val.trans hv6_take, hb1, hrep, hbcast⟩⟩

/-- Unconditional postcondition for `Used.set_ip_addrs`: `false` leaves `used`
unchanged, and `true` establishes `PollOwnRel used1.own ipAddrs.val`. -/
theorem used_set_ip_addrs_own_spec {D : Type} {used used1 : interface.Used D} {now : U64}
    {ipAddrs : Slice IpCidr} {ok_ : Bool}
    (h : interface.Used.set_ip_addrs used now ipAddrs = ok (ok_, used1)) :
    (ok_ = false → used1 = used) ∧ (ok_ = true → PollOwnRel used1.own ipAddrs.val) :=
  let ⟨hf, ht⟩ := used_set_ip_addrs_inv h
  ⟨hf, fun hok => by
    obtain ⟨_, _, _, _, hlist, hs4, hs6, hb1, hrep, hbcast⟩ := ht hok
    rw [used_answer_broadcasts_own hbcast, used_replace_own hrep]
    exact pollOwnRel_of_may_hold hlist hs4 hs6 hb1⟩

/-- Unconditional postcondition for `Port.new`: every `Ok port` holds a `used`
port whose `own` satisfies `PollOwnRel used.own set.addrs`. -/
theorem port_new_own_spec {D : Type} {driver : fictionet_stack.device.Device D}
    {device : D} {set : PortSet} {addrs : Slice IpCidr} {port : interface.Port (Recorded D)}
    (hsame : addrs.val = set.addrs)
    (hnew : interface.Port.new (recording driver) (.new device) set.hardware set.random addrs =
      ok (.Ok port)) :
    ∃ used, port.used = some used ∧ PollOwnRel used.own set.addrs := by
  obtain ⟨_, _, _, _, _, _, _, u1, _, _, _, _, _, _, _, hset, rfl⟩ :=
    Effect.Interface.port_new_ok_inv hnew
  exact ⟨u1, rfl, hsame ▸ (used_set_ip_addrs_own_spec hset).2 rfl⟩

/-- Unconditional instantiation of `ConfigLinkSpec driver PollOwnRel` for every driver. -/
theorem configLinkSpec_of_router {D : Type} (driver : fictionet_stack.device.Device D) :
    ConfigLinkSpec driver PollOwnRel where
  port_new := fun _ hsame hnew => port_new_own_spec hsame hnew
  used_set_ip_addrs := fun hset => used_set_ip_addrs_own_spec hset

/-- Concrete `PortConfigContract` for `Link.PlacesLinkRel`. -/
theorem places_portConfigContract {D : Type} (driver : fictionet_stack.device.Device D) :
    PortConfigContract driver Link.PlacesLinkRel where
  port_new := (configLinkSpec_of_router driver).port_new
  used_set_ip_addrs := (configLinkSpec_of_router driver).used_set_ip_addrs
  port_new_link := fun hcap hsame hat hfresh hnew hu =>
    ⟨Link.places_port_new_link hcap hsame hat hfresh hnew hu,
     Link.placesCreditBound_port_new hnew hu,
     (fun _ => (Link.placesOwedUpInv_port_new hnew hu).2),
     by rw [Link.places_port_new_now_zero hnew hu]; exact Nat.zero_le _⟩
  used_set_ip_addrs_link := fun hown hnu4 h hnow hrun =>
    let h1 := Link.places_used_set_ip_addrs_link hown h.1 hnow hrun
    ⟨h1, Link.placesCreditBound_used_set_ip_addrs h.1.inv h.1.extra h.2.1 hrun,
     (fun he => (Link.placesOwedUpInv_used_set_ip_addrs h.1.inv hnu4
       (h.2.2.1 (by
         rcases h.1.medium_eq with ⟨_, hd⟩ | ⟨he0, _⟩
         · rcases h1.medium_eq with ⟨hi1, _⟩ | ⟨_, hd1, _⟩
           · rw [hi1] at he; cases he
           · dsimp only at hd1; rw [hd] at hd1; cases hd1
         · exact he0)) hrun).2),
     by
       have hle := (Top.places_set_ip_addrs_now_limit _ _ _ _ _ (hnow.symm ▸ h.2.2.2) hrun).1
       exact hnow ▸ hle⟩

private theorem places_shrink_lookups {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (rule : rules.Rule R) {after : router.Router Ports Routes Slots R} {v' : View R}
    (hrel' : PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel after v')
    (hup' : PortsUpCleanPoll (portsIn after.table.ports) v'.ms) :
    ∃ v'', Moves rule v' [] v'' ∧
      PollStateRel portsIn routesIn slotsIn Link.PlacesLinkRel after v'' ∧
      ∀ lk ∈ v''.lookups, ∀ used,
        ((portsIn after.table.ports)[lk.hop.1]?).bind (·.used) = some used →
        (∃ k ∈ v''.held, k.Asked lk.hop) ∨ Link.IsPendingOnLink lk.hop.1 used.link lk.hop := by
  classical
  let keep : Lookup → Bool := fun lk =>
    decide ((∃ k ∈ v'.held, k.Asked lk.hop) ∨
      ∃ used, ((portsIn after.table.ports)[lk.hop.1]?).bind (·.used) = some used ∧
        Link.IsPendingOnLink lk.hop.1 used.link lk.hop)
  refine ⟨{ v' with lookups := v'.lookups.filter keep },
    Link.moves_ends_filter_lookups rule v' keep (fun lk _ hkf k hk hka => by
      have htrue : keep lk = true := decide_eq_true (Or.inl ⟨k, hk, hka⟩)
      rw [htrue] at hkf; cases hkf),
    ⟨⟨hrel'.core.ports_rel, hrel'.core.routes_eq, hrel'.core.now_eq, hrel'.core.expiry_le,
      hrel'.core.rule_eq, hrel'.core.id_eq, hrel'.core.host_limit, hrel'.core.at_hand_lt,
      hrel'.core.queue_rel, hrel'.core.written_rel⟩,
     fun p used set hu hat =>
       ⟨Link.placesLinkStateRel_filter_lookups (hrel'.links p used set hu hat).1 keep
          (fun lk _ hp => decide_eq_true (Or.inr ⟨used, by rw [hp.1]; exact hu, ⟨rfl, hp.2⟩⟩)),
        (hrel'.links p used set hu hat).2.1,
        (fun heth k hk item hg => by
          cases item with
          | Unreachable4 _ | Unreachable _ =>
            exact False.elim (Link.owedUpNoUnreach_iff.mp (hup' p used hu).1 k hk _ hg)
          | NoSource addr =>
            obtain ⟨hor, ha0, hmc⟩ := (hrel'.links p used set hu hat).2.2.1 heth k hk (.NoSource addr) hg
            refine ⟨hor.elim (fun himp => Or.inl fun hka => ?_) Or.inr, ha0, hmc⟩
            obtain ⟨lk, hlk_mem, hlk_hop⟩ := himp hka
            exact ⟨lk, List.mem_filter.mpr ⟨hlk_mem, decide_eq_true (Or.inl (hlk_hop.symm ▸ hka))⟩, hlk_hop⟩
          | Address _ | Parameters _ | GivenUp _ => trivial),
        (hrel'.links p used set hu hat).2.2.2⟩,
     hrel'.lookups_nodup.sublist (List.Sublist.map _ List.filter_sublist),
     hrel'.now_nonneg, hrel'.ports_v4_unicast, hrel'.port_limits,
     pollWaitingReady_congr (v1 := v') (v2 := { v' with lookups := v'.lookups.filter keep })
       rfl rfl (fun _ _ => rfl) rfl hrel'.waiting_ready,
     pollSlotsBaseReady_congr (v1 := v') (v2 := { v' with lookups := v'.lookups.filter keep })
       rfl rfl (fun _ _ => rfl) rfl hrel'.slots_base_ready⟩,
    fun lk hlk used hu => by
      rcases of_decide_eq_true (List.mem_filter.mp hlk).2 with haw | ⟨used', hu', hp⟩
      · exact Or.inl haw
      · rw [hu] at hu'; obtain rfl := Option.some.inj hu'; exact Or.inr hp⟩

/-- Concrete `PollModeBridge` for router `Places` links. -/
def places_pollModeBridge :
    PollModeBridge Link.PlacesLinkRel (Link.placesModeOpts (fun _ => .normal)) where
  SnapInv := fun port ks => Link.PlacesLinkRelWith (fun q => if q = port then .snapshot ks else .normal)
  snapOpts := fun port ks => Link.placesModeOpts (fun q => if q = port then .snapshot ks else .normal)
  snap_contract := fun port ks =>
    Link.placesLinkContainedContractWith (fun q => if q = port then .snapshot ks else .normal)
  snap_canPull := fun port ks => ⟨ks, by simp⟩
  snap_isKnown6 := fun port ks a h => by simpa [Link.placesModeOpts] using h
  to_snap := fun port u _ _ ks hk6 h =>
    ⟨h.1, h.2.1, fun he => by
      simp only [↓reduceIte]
      by_cases hz : u.link.owed_up_len = 0#usize
      · exact Link.placesOwedUpInv_of_len_zero hz
      · exact Link.placesOwedUpInvWith_normal_to_snapshot (h.2.2.1 he)
          (fun n hn _ hnf hni => Link.used_known6_mem (hk6 hz) n hn hnf hni), h.2.2.2⟩
  to_snap_other := fun port _ q _ _ _ hne h =>
    ⟨h.1, h.2.1, fun he => by simpa only [hne, ↓reduceIte] using h.2.2.1 he, h.2.2.2⟩
  from_snap_zero := fun _ _ _ _ _ hz h =>
    ⟨h.1, h.2.1, fun _ => Link.placesOwedUpInv_of_len_zero hz, h.2.2.2⟩
  from_snap_other := fun port _ q _ _ _ hne h =>
    ⟨h.1, h.2.1, fun he => by simpa only [hne, ↓reduceIte] using h.2.2.1 he, h.2.2.2⟩
  BackedInv := Link.PlacesLinkRelWith (fun _ => .backed)
  backedOpts := Link.placesModeOpts (fun _ => .backed)
  backed_contract := Link.placesLinkContainedContractWith (fun _ => .backed)
  backed_canArrive := fun _ => rfl
  to_backed_zero := fun _ _ _ _ hz h =>
    ⟨h.1, h.2.1, fun _ => Link.placesOwedUpInv_of_len_zero hz, h.2.2.2⟩
  from_backed := fun _ _ _ _ h =>
    ⟨h.1, h.2.1, fun he => Link.placesOwedUpInvWith_backed_to_normal (h.2.2.1 he), h.2.2.2⟩
  upClean_to_sendGuard := fun _ _ _ hc => hc.2.2.2.1

/-- Unconditional `LinkInTimeBridge` for router `Places` links, discharging
bare-IP waits/lookups, all unawaited non-pending lookups, and all IPv4 and
IPv6 waits and lookups. -/
theorem places_linkInTimeBridge {Ports Routes Slots R D : Type} {MTU : Usize}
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
    (hmodes : PollModeBridge Link.PlacesLinkRel (Link.placesModeOpts (fun _ => .normal))) :
    LinkInTimeBridge portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn
      Link.PlacesLinkRel (fun p l lk => Link.IsPendingOnLink p l lk.hop) where
  shrink_lookups := fun hrel' hup' => places_shrink_lookups rule hrel' hup'
  kept_bare_ip_absent := fun hrel hrun hrel' hk hst hu hat hmed hnoref _ _ =>
    places_kept_bare_ip_absent hPorts hRoutes hSlots henv hmodes hrel hrun hrel' hk hst hu hat hmed hnoref
  kept_v4_in_time := fun {s after v v' now k stop found p ip gone asked used set}
      hrel hrun hrel' hk hst hu hat hmed href hprep hge => by
    rcases places_kept_eth_waiting_post hPorts hRoutes hSlots henv hmodes hrel hrun hrel' hk hst hu hmed href with
      ⟨hask, haddr, hpend⟩ | ⟨_, hlt_t⟩
    · obtain ⟨l0, ms, hms, hms_lt, hpr, hdef⟩ := hprep
      have hlinv := hrel'.links p.val used set hu hat
      have hown4 : ∃ own ∈ v'.own p.val, own.length = 4 := by
        have hlen_t : (used.link.addresses.val.take used.link.addresses_len.val).length = used.link.addresses_len.val := by
          rw [List.length_take, used.link.addresses.property]; exact Nat.min_eq_left hlinv.1.inv.addresses_len_le
        have hmem0 : (used.link.addresses.val.take used.link.addresses_len.val)[0]'(by omega) ∈
            used.link.addresses.val.take used.link.addresses_len.val := List.getElem_mem _
        exact ⟨_, (hlinv.1.own_inv hmed).v4_own _ hmem0, (core.num.U32.to_be_bytes _).property⟩
      rcases hpend.2 with ⟨j, hj, n, hn, hp4, ha⟩ | ⟨j, hj, n, _, _, ha⟩
      · have hkept_or : n.kept = .Wanted ∨ n.kept = .Unresolved := by
          cases hnk : n.kept <;> rw [hnk] at hp4 <;> simp [LinkEffect.isPending] at hp4 ⊢
        obtain ⟨_, _, _, _, _, lk, hlk_mem, hlk_hop, _, _⟩ :=
          (hlinv.1.lookup_inv hmed).v4_lookups n (List.mem_of_getElem? hn) hkept_or
        have hlk_in := Link.places_lookup_v4_pending_in_time hlinv.1 hlinv.2.1 hmed hdef hpr hms (by omega)
          hj hn hp4 hlk_mem hlk_hop
          (fun lk1 h1 heq => lookup_unique_of_nodup_map hrel'.lookups_nodup h1 hlk_mem heq) hown4
        refine ⟨lk, hlk_mem, ⟨stop, found, .Port p (.V4 ip), gone, hask ▸ hst, ?_⟩, hlk_in⟩
        simp only [neighbor, List.mem_singleton, hlk_hop, ha, octetsOf]
      · have h16 : ip.val.length = 16 := by dsimp only at ha; rw [← ha]; exact (core.num.U128.to_be_bytes n.address).property
        rw [ip.property] at h16; cases h16
    · omega
  kept_v6_non_tentative_in_time := fun {s after v v' now k stop found p ip gone asked used set}
      hrel hrun hrel' hk hst hu hat hmed hnontent href hprep hge => by
    rcases places_kept_eth_waiting_post hPorts hRoutes hSlots henv hmodes hrel hrun hrel' hk hst hu hmed href with
      ⟨hask, hpend⟩ | ⟨_, hlt_t⟩
    · obtain ⟨l0, ms, hms, hms_lt, hpr, hdef⟩ := hprep
      have hlinv := hrel'.links p.val used set hu hat
      rcases hpend.2 with ⟨j, hj, n, _, _, ha⟩ | ⟨j, hj, n, hn, hp6, ha⟩
      · have h4 : ip.val.length = 4 := by dsimp only at ha; rw [← ha]; exact (core.num.U32.to_be_bytes n.address).property
        rw [ip.property] at h4; cases h4
      · obtain ⟨hne0, hrf, hinc⟩ := (Link.isPending6_eq_true n).mp hp6
        obtain ⟨_, _, _, _, lk, hlk_mem, hlk_hop, _, _, _, _, _⟩ :=
          (hlinv.1.lookup_inv hmed).v6_lookups n (List.mem_of_getElem? hn) hne0 hrf hinc
        have hlk_in := Link.places_lookup_v6_pending_non_tentative_in_time hlinv.1 hlinv.2.1 hmed hnontent hdef hpr hms hms_lt
          hj hn hp6 hlk_mem hlk_hop
          (fun lk1 h1 heq => lookup_unique_of_nodup_map hrel'.lookups_nodup h1 hlk_mem heq)
        refine ⟨lk, hlk_mem, ⟨stop, found, .Port p (.V6 ip), gone, hask ▸ hst, ?_⟩, hlk_in⟩
        simp only [neighbor, List.mem_singleton, hlk_hop, ha, octetsOf]
    · omega
  kept_v6_tentative_in_time := fun {s after v v' now k stop found p ip gone asked used set}
      hrel hrun hrel' hk hst hu hat htent href hprep hge => by
    rcases places_kept_eth_waiting_post hPorts hRoutes hSlots henv hmodes hrel hrun hrel' hk hst hu htent.1 href with
      ⟨hask, hpend⟩ | ⟨_, hlt_t⟩
    · obtain ⟨l0, ms, hms, hms_lt, hpr, hdef⟩ := hprep
      have hlinv := hrel'.links p.val used set hu hat
      rcases hpend.2 with ⟨j, hj, n, _, _, ha⟩ | ⟨j, hj, n, hn, hp6, ha⟩
      · have h4 : ip.val.length = 4 := by dsimp only at ha; rw [← ha]; exact (core.num.U32.to_be_bytes n.address).property
        rw [ip.property] at h4; cases h4
      · obtain ⟨hne0, hrf, hinc⟩ := (Link.isPending6_eq_true n).mp hp6
        obtain ⟨_, _, _, _, lk, hlk_mem, hlk_hop, _, _, _, _, _⟩ :=
          (hlinv.1.lookup_inv htent.1).v6_lookups n (List.mem_of_getElem? hn) hne0 hrf hinc
        obtain ⟨hns, hlt3⟩ := Link.places_lookup_v6_pending_tentative_in_time hlinv.1 hlinv.2.1 htent.1 htent.2.1 htent.2.2
          hdef hpr hms hms_lt hj hn hp6 hlk_mem hlk_hop
          (fun lk1 h1 heq => lookup_unique_of_nodup_map hrel'.lookups_nodup h1 hlk_mem heq)
        refine ⟨lk, hlk_mem, ⟨stop, found, .Port p (.V6 ip), gone, hask ▸ hst, ?_⟩,
          by rw [hlk_hop]; exact (core.num.U128.to_be_bytes n.address).property,
          by rw [hlk_hop]; exact hns, hlt3⟩
        simp only [neighbor, List.mem_singleton, hlk_hop, ha, octetsOf]
    · omega
  lookup_bare_ip_absent := fun h hip hlk hp => h.1.bare_no_lookups hip _ hlk hp
  lookup_v4_in_time := fun {s after v v' now p set used lk} hrel hrun hrel' hu h heth href hprep hnodup hlk hp hl4 hkept hown4 => by
    by_cases hpend : Link.IsPendingOnLink p used.link lk.hop
    · obtain ⟨l0, ms, hms, hms_lt, hpr, hdef⟩ := hprep
      rcases hpend.2 with ⟨j, hj, n, hn, hp4, ha⟩ | ⟨j, hj, n, _, _, ha⟩
      · exact Link.places_lookup_v4_pending_in_time h.1 h.2.1 heth hdef hpr hms (by omega)
          hj hn hp4 hlk (Prod.ext hp ha.symm)
          (fun lk1 h1 heq => lookup_unique_of_nodup_map hnodup h1 hlk heq) hown4
      · have h16 : lk.hop.2.length = 16 := by rw [← ha]; exact (core.num.U128.to_be_bytes n.address).property
        omega
    · rcases hkept with ⟨k, hk, hka⟩ | hp'
      · obtain ⟨stop, found, hop, gone, hst, hmem_nb⟩ := hka
        cases hop with
        | Host => simp [neighbor] at hmem_nb
        | Port pU ip =>
          simp only [neighbor, List.mem_singleton] at hmem_nb
          have hpU : pU.val = p := by have := congrArg Prod.fst hmem_nb; exact this.symm.trans hp
          cases ip with
          | V4 ip4 =>
            have h2eq : lk.hop.2 = ip4.val := congrArg Prod.snd hmem_nb
            rcases places_kept_eth_waiting_post hPorts hRoutes hSlots henv hmodes hrel hrun hrel' hk hst
                (hpU.symm ▸ hu) heth (hpU.symm ▸ href) with ⟨_, _, hpend4⟩ | ⟨hnask, _⟩
            · exact absurd (hpU ▸ (show Link.IsPendingOnLink pU.val used.link lk.hop from
                ⟨hp.trans hpU.symm, by simpa [h2eq] using hpend4.2⟩)) hpend
            · cases hnask
          | V6 ip6 =>
            have h16 : lk.hop.2.length = 16 := by rw [congrArg Prod.snd hmem_nb]; exact ip6.property
            omega
      · exact absurd hp' hpend
  lookup_v6_non_tentative_in_time := fun {s after v v' now p set used lk} hrel hrun hrel' hu h heth hnontent href hprep hnodup hlk hp hl16 hkept hown16 => by
    by_cases hpend : Link.IsPendingOnLink p used.link lk.hop
    · obtain ⟨l0, ms, hms, hms_lt, hpr, hdef⟩ := hprep
      rcases hpend.2 with ⟨j, hj, n, _, _, ha⟩ | ⟨j, hj, n, hn, hp6, ha⟩
      · have h4 : lk.hop.2.length = 4 := by rw [← ha]; exact (core.num.U32.to_be_bytes n.address).property
        omega
      · exact Link.places_lookup_v6_pending_non_tentative_in_time h.1 h.2.1 heth hnontent hdef hpr hms hms_lt
          hj hn hp6 hlk (Prod.ext hp ha.symm)
          (fun lk1 h1 heq => lookup_unique_of_nodup_map hnodup h1 hlk heq)
    · rcases hkept with ⟨k, hk, hka⟩ | hp'
      · obtain ⟨stop, found, hop, gone, hst, hmem_nb⟩ := hka
        cases hop with
        | Host => simp [neighbor] at hmem_nb
        | Port pU ip =>
          simp only [neighbor, List.mem_singleton] at hmem_nb
          have hpU : pU.val = p := by have := congrArg Prod.fst hmem_nb; exact this.symm.trans hp
          cases ip with
          | V4 ip4 =>
            have h4 : lk.hop.2.length = 4 := by rw [congrArg Prod.snd hmem_nb]; exact ip4.property
            omega
          | V6 ip6 =>
            have h2eq : lk.hop.2 = ip6.val := congrArg Prod.snd hmem_nb
            rcases places_kept_eth_waiting_post hPorts hRoutes hSlots henv hmodes hrel hrun hrel' hk hst
                (hpU.symm ▸ hu) heth (hpU.symm ▸ href) with ⟨_, hpend6⟩ | ⟨hnask, _⟩
            · exact absurd (hpU ▸ (show Link.IsPendingOnLink pU.val used.link lk.hop from
                ⟨hp.trans hpU.symm, by simpa [h2eq] using hpend6.2⟩)) hpend
            · cases hnask
      · exact absurd hp' hpend
  lookup_v6_tentative_in_time := fun {s after v v' now p set used lk} hrel hrun hrel' hu h htent href hprep hnodup hlk hp hl16 hkept hown16 => by
    by_cases hpend : Link.IsPendingOnLink p used.link lk.hop
    · obtain ⟨l0, ms, hms, hms_lt, hpr, hdef⟩ := hprep
      rcases hpend.2 with ⟨j, hj, n, _, _, ha⟩ | ⟨j, hj, n, hn, hp6, ha⟩
      · have h4 : lk.hop.2.length = 4 := by rw [← ha]; exact (core.num.U32.to_be_bytes n.address).property
        omega
      · exact Link.places_lookup_v6_pending_tentative_in_time h.1 h.2.1 htent.1 htent.2.1 htent.2.2 hdef hpr hms hms_lt
          hj hn hp6 hlk (Prod.ext hp ha.symm)
          (fun lk1 h1 heq => lookup_unique_of_nodup_map hnodup h1 hlk heq)
    · rcases hkept with ⟨k, hk, hka⟩ | hp'
      · obtain ⟨stop, found, hop, gone, hst, hmem_nb⟩ := hka
        cases hop with
        | Host => simp [neighbor] at hmem_nb
        | Port pU ip =>
          simp only [neighbor, List.mem_singleton] at hmem_nb
          have hpU : pU.val = p := by have := congrArg Prod.fst hmem_nb; exact this.symm.trans hp
          cases ip with
          | V4 ip4 =>
            have h4 : lk.hop.2.length = 4 := by rw [congrArg Prod.snd hmem_nb]; exact ip4.property
            omega
          | V6 ip6 =>
            have h2eq : lk.hop.2 = ip6.val := congrArg Prod.snd hmem_nb
            rcases places_kept_eth_waiting_post hPorts hRoutes hSlots henv hmodes hrel hrun hrel' hk hst
                (hpU.symm ▸ hu) htent.1 (hpU.symm ▸ href) with ⟨_, hpend6⟩ | ⟨hnask, _⟩
            · exact absurd (hpU ▸ (show Link.IsPendingOnLink pU.val used.link lk.hop from
                ⟨hp.trans hpU.symm, by simpa [h2eq] using hpend6.2⟩)) hpend
            · cases hnask
      · exact absurd hp' hpend

/-- Unconditional top-level containment theorem for `RouterAccept.native` against
the exact `RouterAccept.Contained` statement, specialized to router `Places`
links (`Link.PlacesLinkRel`). -/
theorem router_contained {D R Ports Routes Slots : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)}
    (driver : fictionet_stack.device.Device D) (rule : rules.Rule R) (slots : Slots)
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn) :
    Contained rule (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule) :=
  let hmodes := places_pollModeBridge
  let henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn Link.PlacesLinkRel
      (Link.placesModeOpts (fun _ => .normal)) :=
    ⟨Link.placesLinkContainedContract⟩
  contained_from_passEnv driver rule slots hPorts hRoutes hSlots hmodes
    (fun h => ⟨h.1, h.2.2.2⟩) (fun now h => Link.placesLinkRel_at now h)
    (places_portConfigContract driver)
    henv
    (pollInTime_of_bridge hPorts (places_linkInTimeBridge hPorts hRoutes hSlots henv hmodes))

end RouterProofs.Contained.Top
