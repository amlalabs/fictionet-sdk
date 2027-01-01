import RouterProofs.Contained.Top.PollSteps
import RouterProofs.Contained.Link.Contract
import RouterProofs.Contained.Packets.OptionsFault
import RouterProofs.Contained.Packets.OptionsRoute
import RouterProofs.Contained.Packets.Leaves
import RouterProofs.Contained.Ways.TableReport
import RouterProofs.Effect.Options.Fault
import RouterProofs.Effect.Options.HasRoute
import CodecMeaning.Checksum.Folding
import LinkLayer.Effect.Decide
import LinkLayer.Top.Hardware
import CoreProofs.Lemmas.Loop.For
import RouterProofs.Contained.Top.Moves

/-! # Unconditional table validity, option soundness, and source-route discharge lemmas

Sits strictly below `Pass.lean` and `PassComposed.lean` so both can consume:
- `ownsV4Spec_of_portsAddrsRel`, `linkMtuSpec_of_links`, `neighborLookupSpec_of_links`,
  `tableLimitsInv_of_pollState`, `sourceTowardsV4Spec_of_portsAddrsRel`, and
  `routes_valid_of_pollState` (discharging all six table-validity obligations directly
  from `CorePortsRel`, `LinkContainedContract`, `PortsLinkRel`, `PollPortsV4Unicast`,
  `PollPortLimits`, `LimitInv`, and `0 ≤ v.now.micros.val`);
- `options_ok_of_fault_none` (`Effect.Options.OptionsOk` and `Packets.NoDupOnce` under
  `options.fault hdr = ok none`);
- `fault_wrong_of_seenSpec`, `has_route_of_seenSpec`, `is_strict_of_seenSpec`,
  `next_stop_of_seenSpec`, and `sourceRouteSpec_of_seenSpec_passing`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## 1. Table validity discharge (`OwnsV4`, `SourceTowardsV4`, `LinkMtu`, `NeighborLookup`, `TableLimits`) -/

/-- Direct discharge of `Packets.OwnsV4Spec` from `Ways.PortsAddrsRel`. -/
theorem ownsV4Spec_of_portsAddrsRel {D R : Type} {ports : Slice (interface.Port D)} {v : View R}
    (hrel : Ways.PortsAddrsRel ports.val v) (orig : rules.Origin) :
    Packets.OwnsV4Spec ports orig (v.Mine orig) := fun a => by
  obtain ⟨b, hb, hiff⟩ := Ways.interface_owns_spec Ways.kindsSpec hrel orig (.V4 a)
  rw [hb, WP.spec_ok]; exact hiff

/-- Direct discharge of `Ways.LinkMtuSpec` from `LinkContainedContract` and `PortsLinkRel`. -/
theorem linkMtuSpec_of_links {D R : Type} {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {ports : List (interface.Port D)} {v : View R}
    (hlinks : Link.PortsLinkRel LinkInv (fun u => u.link) ports v) :
    Ways.LinkMtuSpec ports v :=
  hc.toLinkMtuSpec fun p used set hu hat =>
    ⟨used.link, hlinks p used set hu hat,
      fun a {inst'} => (LinkEffect.supports_family_eq (mem := inst') used.link a).trans
        (LinkEffect.supports_family_eq (mem := Effect.Places.placesMem) used.link a).symm,
      fun _ => rfl⟩

/-- Direct discharge of `Ways.NeighborLookupSpec` from `LinkContainedContract` and `PortsLinkRel`. -/
theorem neighborLookupSpec_of_links {D R : Type} {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {ports : List (interface.Port D)} {v : View R}
    (hlinks : Link.PortsLinkRel LinkInv (fun u => u.link) ports v) :
    Ways.NeighborLookupSpec ports v :=
  hc.toNeighborLookupSpec fun p used set hu hat =>
    ⟨used.link, hlinks p used set hu hat,
      fun {inst'} => (LinkHardware.hardware_addr_spec inst' used.link).trans
        (LinkHardware.hardware_addr_spec Effect.Places.placesMem used.link).symm,
      fun a => by unfold interface.Used.neighbor; simp only [lift, bind_ok]⟩

/-- Direct discharge of `Ways.TableLimitsInv` from host `LimitInv` and `PollPortLimits`. -/
theorem tableLimitsInv_of_pollState {D R : Type}
    {ports : List (interface.Port D)} {hostLim : fictionet_layer_ip.icmp.Limit} {v : View R}
    (hhost : IpLayerQueue.LimitInv hostLim (Messages.pastTimes .Host v.told))
    (hpl : PollPortLimits ports hostLim v.now v.told) :
    Ways.TableLimitsInv ports hostLim v.now v.told :=
  ⟨⟨⟨_, List.Sublist.refl _, hhost⟩, hpl.1⟩, hpl.2⟩

private theorem interface_used_source_for_v4_none {D : Type} (used : interface.Used D)
    (dst : Array U8 4#usize) (hnone : interface.Used.source_for used (.V4 dst) = ok none) :
    ∀ gc ∈ used.own.list, ∀ x : Array U8 4#usize, gc.address = .V4 x → ¬ Ways.IsUnicastOctets x.val := by
  unfold interface.Used.source_for at hnone
  obtain ⟨v4, n4, _, _, hsplit, hv4_take, _, _, _, _, _⟩ := IpGiven.given_addrs_split_spec used.own
  simp only [hsplit, bind_ok, uncurry_apply_pair, lift] at hnone
  obtain ⟨res, hsel, hrfc⟩ :=
    IpLayerRoutes.select_source4_rfc (Array.to_slice v4) n4 (core.num.U32.from_be_bytes dst)
  rw [hsel, bind_ok] at hnone
  cases res with
  | some _ =>
    unfold fictionet_core.addresses.Address.v4 at hnone; simp only [lift, bind_ok] at hnone
    have h := Library.ok_inj hnone; cases h
  | none =>
    intro gc hgc x hgx huni
    have hc4 : ({ address := core.num.U32.from_be_bytes x, «prefix» := gc.length } : fictionet_layer_ip.Cidr4) ∈
        IpGiven.fours used.own.list := List.mem_filterMap.mpr ⟨gc, hgc, by rw [hgx]⟩
    have hmem : ({ address := (core.num.U32.from_be_bytes x).bv, prefixLen := gc.length.val } : FictionetSpec.Ip.Ip4Candidate) ∈
        ((Array.to_slice v4).val.take n4.val).map (fun c => ⟨c.address.bv, c.«prefix».val⟩) := by
      rw [Array.val_to_slice, hv4_take]
      exact List.mem_map.mpr ⟨{ address := core.num.U32.from_be_bytes x, «prefix» := gc.length }, hc4, rfl⟩
    have hnv := hrfc _ hmem
    have hbe : (core.num.U32.from_be_bytes x).bv.toNat = Wire.beNat x.val := CodecMeaning.u32_from_be_bytes x
    rcases huni with ⟨_, h1, h2, h3, h4⟩ | ⟨h16, _, _⟩
    · exact hnv ⟨by rw [hbe]; exact h1, by rw [hbe]; exact h2, by rw [hbe]; exact h3,
        fun heq => h4 (by dsimp only at heq; rw [← hbe, heq]; rfl)⟩
    · have hx4 : x.val.length = 4 := x.property; omega

private theorem interface_source_for_v4_none {D R : Type} {ports : Slice (interface.Port D)} {v : View R}
    (hrel : Ways.PortsAddrsRel ports.val v) (port : Usize) (dst : Array U8 4#usize)
    (hnone : interface.source_for ports port (.V4 dst) = ok none) :
    ∀ addr n, v.Has port.val addr n → addr.length = 4 → ¬ Ways.IsUnicastOctets addr := by
  intro addr n hh hlen huni
  obtain ⟨used, hu, gc, hgc, hga, _⟩ := (Ways.portsAddrsRel_has_iff hrel port.val addr n).mp hh
  unfold interface.source_for at hnone
  rw [Effect.Interface.at_ok, bind_ok, hu] at hnone
  cases haddr : gc.address with
  | V4 x =>
    have hax : x.val = addr := by rw [← hga, haddr]; rfl
    exact interface_used_source_for_v4_none used dst hnone gc hgc x haddr (hax.symm ▸ huni)
  | V6 x =>
    have hx16 : x.val.length = 16 := x.property
    have hax : x.val = addr := by rw [← hga, haddr]; rfl
    have hlen16 : x.val.length = addr.length := congrArg List.length hax
    omega

private theorem scan_source_v4_none {D R : Type} {ports : Slice (interface.Port D)} {v : View R}
    (hrel : Ways.PortsAddrsRel ports.val v) (dst : Array U8 4#usize)
    (loop : Usize → Result (Option fictionet_core.addresses.Address))
    (hstep : ∀ i : Usize, i < Slice.len ports →
      loop i = do
        let src ← interface.source_for ports i (.V4 dst)
        if core.option.Option.is_some src then ok src else let i1 ← i + 1#usize; loop i1) :
    ∀ (k : Nat) (i : Usize), (Slice.len ports).val - i.val = k → loop i = ok none →
      ∀ p, i.val ≤ p → p < ports.length →
        ∀ addr n, v.Has p addr n → addr.length = 4 → ¬ Ways.IsUnicastOctets addr := by
  intro k; induction k with
  | zero => intro i hk _ p hle hlt; rw [Slice.len_val] at hk; omega
  | succ k ih =>
    intro i hk hnone p hle hlt addr n hh hlen huni
    have hilt : i < Slice.len ports := by show i.val < (Slice.len ports).val; rw [Slice.len_val]; omega
    rw [hstep i hilt] at hnone
    obtain ⟨src, hsrc, hrest⟩ := Library.bind_ok_inv hnone
    cases src with
    | some _ =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hrest
      have h := Library.ok_inj hrest; cases h
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨i1, hi1, hi1v⟩ := Loop.loopIndex_next i (Slice.len ports) hilt
      rw [hi1, bind_ok] at hrest
      by_cases hp : p = i.val
      · exact interface_source_for_v4_none hrel i dst hsrc addr n (hp ▸ hh) hlen huni
      · exact ih i1 (by omega) hrest p (by omega) hlt addr n hh hlen huni

/-- Discharge of `Packets.SourceTowardsV4Spec` from `Ways.PortsAddrsRel` and `PollPortsV4Unicast`. -/
theorem sourceTowardsV4Spec_of_portsAddrsRel {Ports Routes D R : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn) (routeRoom : room.Room Routes RouteBy)
    {v : View R} (t : table.Table Ports Routes)
    (hrel : Ways.PortsAddrsRel (portsIn t.ports) v) (huni : PollPortsV4Unicast v) :
    Packets.SourceTowardsV4Spec portRoom routeRoom t v := fun hop dst => by
  obtain ⟨o, ho, hsome⟩ := Ways.table_source_towards_spec hPorts routeRoom t hrel hop (.V4 dst)
  rw [ho, WP.spec_ok]
  cases o with
  | some a =>
    cases a with
    | V4 me => obtain ⟨_, p, n, hh⟩ := hsome (.V4 me) rfl; exact ⟨p, n, hh⟩
    | V6 me =>
      obtain ⟨hlen, _, _, _⟩ := hsome (.V6 me) rfl
      have h16 : me.val.length = 16 := me.property; have h4 : dst.val.length = 4 := dst.property
      dsimp only [Ways.addrOctets] at hlen; omega
  | none =>
    intro p addr n hh hlen4
    obtain ⟨ports, hall, hs, _, _⟩ := Room.all_spec hPorts t.ports
    have hrel' : Ways.PortsAddrsRel ports.val v := hs.symm ▸ hrel
    have hplt : p < ports.length := by
      obtain ⟨_, hu, _, _, _, _⟩ := (Ways.portsAddrsRel_has_iff hrel' p addr n).mp hh
      cases hget : ports.val[p]? with
      | none => rw [hget] at hu; cases hu
      | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
    unfold table.Table.source_towards at ho; rw [hall, bind_ok] at ho
    cases hop with
    | Host =>
      have hzero : (0#usize).val = 0 := by scalar_tac
      exact scan_source_v4_none hrel' dst (table.Table.source_towards_loop0 (.V4 dst) ports)
        (fun i hlt => by rw [table.Table.source_towards_loop0]; simp only [hlt, ↓reduceIte])
        (Slice.len ports).val 0#usize (by rw [hzero]; omega) ho p (by omega) hplt addr n hh hlen4 (huni p addr n hh hlen4)
    | Port _ _ =>
      obtain ⟨src, _, hrest⟩ := Library.bind_ok_inv ho
      cases src with
      | some _ =>
        simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hrest
        have h := Library.ok_inj hrest; cases h
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrest
        have hzero : (0#usize).val = 0 := by scalar_tac
        exact scan_source_v4_none hrel' dst (table.Table.source_towards_loop1 (.V4 dst) ports)
          (fun i hlt => by rw [table.Table.source_towards_loop1]; simp only [hlt, ↓reduceIte])
          (Slice.len ports).val 0#usize (by rw [hzero]; omega) hrest p (by omega) hplt addr n hh hlen4 (huni p addr n hh hlen4)

/-! ## 2. `options_ok` and `source_route` discharge -/

private theorem headerLength_le60_of_v4 {p : Octets} (hv4 : IsV4 p) : headerLength p ≤ 60 := by
  unfold headerLength; rw [ite_eq_left hv4]; omega

private theorem header4_len_le60 {p hdr : Slice U8} (h0 : 0 < p.length)
    (hhdr : header.header4 p = ok hdr) : hdr.length ≤ 60 := by
  unfold header.header4 at hhdr
  obtain ⟨i, hi, hidx⟩ := Library.bind_ok_inv hhdr
  obtain ⟨n, hn, _, hn60⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec p h0)
  obtain rfl := Library.ok_inj (hn.symm.trans hi)
  have hv := Library.index_to_ok hidx
  show hdr.val.length ≤ 60; rw [hv, List.length_take]; omega

private theorem options_refl_of_not_mine (w : Writer) (dest : Octets) (hnm : ¬ w.mine dest)
    (opts : Octets) (hfr : Packets.OptionsFramed opts) :
    Options (some w) false dest opts dest opts := by
  generalize hk : opts.length = k
  induction k using Nat.strong_induction_on generalizing opts with
  | _ k ih =>
    subst hk
    match opts with
    | [] => exact .none dest
    | b :: rest =>
      unfold Packets.OptionsFramed at hfr
      by_cases hb0 : b.val = 0
      · have hbe : b = 0#u8 := UScalar.eq_of_val_eq (by scalar_tac)
        rw [hbe]; exact .ended dest rest
      · rw [ite_eq_right hb0] at hfr
        by_cases hb1 : b.val = 1
        · have hbe : b = 1#u8 := UScalar.eq_of_val_eq (by scalar_tac)
          rw [ite_eq_left hb1] at hfr; rw [hbe]
          exact .blank (ih rest.length (by simp) rest hfr rfl)
        · rw [ite_eq_right hb1] at hfr
          match rest with
          | [] => exact hfr.elim
          | len :: tail =>
            obtain ⟨h2, hle, hfr'⟩ := hfr
            let o : Octets := b :: len :: tail.take (len.val - 2)
            let rem : Octets := tail.drop (len.val - 2)
            have hsplit : b :: len :: tail = o ++ rem := by
              show b :: len :: tail = b :: len :: (tail.take (len.val - 2) ++ tail.drop (len.val - 2))
              rw [List.take_append_drop]
            have hopt : IsOption o := by
              refine ⟨by simp [o], ?_, ?_⟩
              · have : byte o 1 = len.val := rfl
                rw [this]; simp only [o, List.length_cons, List.length_take, Nat.min_eq_left hle]; omega
              · have : byte o 0 = b.val := rfl
                rw [this]; omega
            have hrest := ih rem.length (by simp [rem]; omega) rem hfr' rfl
            rw [hsplit]
            by_cases hr : IsRoute o
            · exact .route hopt hr (.ends fun w' hw' hm => absurd (Option.some.inj hw' ▸ hm) hnm) hrest
            · exact .wrote hopt hr (fun h => by cases h) (.stays (some w) o) hrest

private theorem view_next_of_not_mine {R : Type} (v : View R) (k : Kept)
    (hnm : ¬ v.Mine k.source (destination k.octets))
    (hfr : Packets.OptionsFramed (part k.octets 20 (headerLength k.octets - 20))) :
    v.Next k (destination k.octets) := by
  unfold View.Next
  by_cases hc : k.Passes ∧ IsV4 k.octets
  · rw [ite_eq_left hc]
    exact ⟨_, options_refl_of_not_mine (v.writer k) (destination k.octets) hnm _ hfr⟩
  · rw [ite_eq_right hc]

/-- Discharge of option soundness under the exact condition checked by `Table.find`
(`options.fault hdr = ok none`). -/
theorem options_ok_of_fault_none {k : Kept} (hwhole : Whole k.octets) (hv4 : IsV4 k.octets)
    (hdr : Slice U8) (hhdr : hdr.val = k.octets.take (headerLength k.octets))
    (hfault : options.fault hdr = ok none) :
    Effect.Options.OptionsOk hdr ∧ Packets.NoDupOnce (part k.octets 20 (headerLength k.octets - 20)) := by
  have hw4 : 20 ≤ headerLength k.octets ∧ headerLength k.octets ≤ k.octets.length := by
    unfold Whole at hwhole; rw [ite_eq_left hv4] at hwhole; exact ⟨hwhole.1, hwhole.2.1⟩
  have h60 : headerLength k.octets ≤ 60 := headerLength_le60_of_v4 hv4
  have hlen : hdr.length = headerLength k.octets := by show hdr.val.length = _; rw [hhdr, List.length_take, Nat.min_eq_left hw4.2]
  have hdrop : hdr.val.drop 20 = part k.octets 20 (headerLength k.octets - 20) := by rw [hhdr]; unfold part; rw [List.drop_take]
  have hok : Effect.Options.OptionsOk hdr := by
    have hsp := Effect.Options.fault_spec hdr (by omega) (by omega); rw [hfault, WP.spec_ok] at hsp; exact hsp rfl
  have hnd : Packets.NoDupOnce (part k.octets 20 (headerLength k.octets - 20)) := by
    have hsp := Packets.fault_contained_spec hdr (by omega) (by omega); rw [hfault, WP.spec_ok] at hsp; rw [← hdrop]; exact hsp.2.2
  exact ⟨hok, hnd⟩

/-- Discharge of `Ways.SourceRouteSpec.fault_wrong` from `Packets.SeenSpec`. -/
theorem fault_wrong_of_seenSpec {bytes : Slice U8} {seen : header.Seen} {k : Kept}
    (hs : Packets.SeenSpec bytes seen) (hoct : k.octets = seen.octets.val)
    (octet : U8) (hf : seen.fault = some octet) (hv4 : IsV4 k.octets) :
    WrongAt k.octets octet.val := by
  have hw4 : 20 ≤ headerLength k.octets ∧ headerLength k.octets ≤ k.octets.length := by
    have hw := hoct ▸ hs.whole; unfold Whole at hw; rw [ite_eq_left hv4] at hw; exact ⟨hw.1, hw.2.1⟩
  have h0 : 0 < seen.octets.length := by show 0 < seen.octets.val.length; rw [← hoct]; omega
  have hle : headerLength seen.octets.val ≤ seen.octets.length := by show _ ≤ seen.octets.val.length; rw [← hoct]; exact hw4.2
  obtain ⟨hdr, hhdr, hlen, h60, hval⟩ := Library.ok_of_spec (Packets.header4_eq seen.octets h0 (hoct ▸ hv4) hle)
  have hfault : options.fault hdr = ok (some octet) := hf ▸ hs.v4_fault_eq (hoct ▸ hv4) hdr hhdr
  have harea : hdr.val.drop 20 = part k.octets 20 (headerLength k.octets - 20) := by rw [hval, ← hoct]; unfold part; rw [List.drop_take]
  exact Packets.fault_wrongAt_of_some hdr k.octets octet (by rw [hlen, ← hoct]; exact hw4.1) h60 harea hfault

/-- Discharge of `Ways.SourceRouteSpec.has_route` from `Packets.SeenSpec`. -/
theorem has_route_of_seenSpec {R : Type} {bytes : Slice U8} {seen : header.Seen} {v : View R} {k : Kept}
    (hs : Packets.SeenSpec bytes seen) (hoct : k.octets = seen.octets.val)
    (hdr : Slice U8) (hhdr : header.header4 seen.octets = ok hdr) (hf : seen.fault = none) :
    ∃ b, options.has_route hdr = ok b ∧ (b = false → ∀ a, v.Next k a ↔ a = destination k.octets) := by
  by_cases hv4 : IsV4 k.octets
  · have hw4 : 20 ≤ headerLength k.octets ∧ headerLength k.octets ≤ k.octets.length := by
      have hw := hoct ▸ hs.whole; unfold Whole at hw; rw [ite_eq_left hv4] at hw; exact ⟨hw.1, hw.2.1⟩
    have h0 : 0 < seen.octets.length := by show 0 < seen.octets.val.length; rw [← hoct]; omega
    have hle : headerLength seen.octets.val ≤ seen.octets.length := by show _ ≤ seen.octets.val.length; rw [← hoct]; exact hw4.2
    obtain ⟨hdr0, hhdr0, hlen0, h60, hval0⟩ := Library.ok_of_spec (Packets.header4_eq seen.octets h0 (hoct ▸ hv4) hle)
    obtain rfl := Library.ok_inj (hhdr.symm.trans hhdr0)
    have hfault : options.fault hdr = ok none := hf ▸ hs.v4_fault_eq (hoct ▸ hv4) hdr hhdr
    have hfsp := Packets.fault_contained_spec hdr (by rw [hlen0, ← hoct]; exact hw4.1) h60
    rw [hfault, WP.spec_ok] at hfsp
    have hfr : Packets.OptionsFramed (hdr.val.drop 20) := (Packets.optionsFramed_iff_frame_error_none (hdr.val.drop 20) 20).mpr hfsp.1
    obtain ⟨b, hb, hbiff⟩ := Library.ok_of_spec (Packets.has_route_spec_framed hdr (by rw [hlen0, ← hoct]; exact hw4.1) h60 hfr)
    refine ⟨b, hb, fun hbf a => ?_⟩
    have harea : hdr.val.drop 20 = part k.octets 20 (headerLength k.octets - 20) := by rw [hval0, ← hoct]; unfold part; rw [List.drop_take]
    have hnsr : ∀ q op, (q, op) ∈ (framing k.octets).items → (FictionetSpec.Ip.decodeIpv4Option op).isSourceRoute = false := by
      intro q op hmem
      by_cases hsr : (FictionetSpec.Ip.decodeIpv4Option op).isSourceRoute = true
      · cases op with
        | single tag => cases tag <;> simp [FictionetSpec.Ip.decodeIpv4Option, FictionetSpec.Ip.Ipv4Option.isSourceRoute] at hsr
        | tlv kind sz d =>
          have hk : kind = 131 ∨ kind = 137 := by
            by_contra hne
            have h131 : kind ≠ 131 := fun h => hne (Or.inl h)
            have h137 : kind ≠ 137 := fun h => hne (Or.inr h)
            unfold FictionetSpec.Ip.decodeIpv4Option at hsr
            simp only [h131, h137, ↓reduceIte] at hsr
            repeat' (split at hsr)
            all_goals simp [FictionetSpec.Ip.Ipv4Option.isSourceRoute] at hsr
          have hha : Packets.HasRouteArea (hdr.val.drop 20) 131 ∨ Packets.HasRouteArea (hdr.val.drop 20) 137 := by
            rw [harea]; rcases hk with rfl | rfl
            · exact Or.inl ⟨q, sz, d, hmem⟩
            · exact Or.inr ⟨q, sz, d, hmem⟩
          have ht := hbiff.mpr hha; rw [hbf] at ht; cases ht
      · cases hb0 : (FictionetSpec.Ip.decodeIpv4Option op).isSourceRoute with
        | false => rfl
        | true => exact absurd hb0 hsr
    have hnext_d : v.Next k (destination k.octets) :=
      Packets.view_next_of_no_route v k (harea ▸ hfr) hnsr
    exact ⟨fun ha => Packets.view_next_unique v k ha hnext_d (fun _ => headerLength_le60_of_v4 hv4),
      fun ha => ha ▸ hnext_d⟩
  · have h20 := Effect.Header.validSeen_len_ge20 hs.valid
    have h60 : hdr.length ≤ 60 := header4_len_le60 (by omega) hhdr
    obtain ⟨b, hb⟩ := Effect.Options.has_route_total hdr (by scalar_tac)
    have hnext_d : v.Next k (destination k.octets) := Packets.view_next_of_not_v4 v k hv4
    exact ⟨b, hb, fun _ a =>
      ⟨fun ha => Packets.view_next_unique v k ha hnext_d (fun h => absurd h hv4), fun ha => ha ▸ hnext_d⟩⟩

/-- Discharge of `Ways.SourceRouteSpec.is_strict` from `Packets.SeenSpec` for IPv4 packets. -/
theorem is_strict_of_seenSpec {R : Type} {bytes : Slice U8} {seen : header.Seen} {v : View R} {k : Kept}
    (hs : Packets.SeenSpec bytes seen) (hoct : k.octets = seen.octets.val) (hv4 : IsV4 k.octets)
    (hdr : Slice U8) (hhdr : header.header4 seen.octets = ok hdr) (hf : seen.fault = none) :
    ∃ b, options.is_strict hdr = ok b ∧
      (b = true → HasRoute k.octets 137) ∧
      (b = false → ¬ v.Mine k.source (destination k.octets) → ∀ a, v.Next k a ↔ a = destination k.octets) := by
  have hw4 : 20 ≤ headerLength k.octets ∧ headerLength k.octets ≤ k.octets.length := by
    have hw := hoct ▸ hs.whole; unfold Whole at hw; rw [ite_eq_left hv4] at hw; exact ⟨hw.1, hw.2.1⟩
  have h0 : 0 < seen.octets.length := by show 0 < seen.octets.val.length; rw [← hoct]; omega
  have hle : headerLength seen.octets.val ≤ seen.octets.length := by
    show headerLength seen.octets.val ≤ seen.octets.val.length; rw [← hoct]; exact hw4.2
  obtain ⟨hdr0, hhdr0, hlen0, h60, hval0⟩ := Library.ok_of_spec (Packets.header4_eq seen.octets h0 (hoct ▸ hv4) hle)
  obtain rfl := Library.ok_inj (hhdr.symm.trans hhdr0)
  have hfault : options.fault hdr = ok none := hf ▸ hs.v4_fault_eq (hoct ▸ hv4) hdr hhdr
  have hfsp := Packets.fault_contained_spec hdr (by rw [hlen0, ← hoct]; exact hw4.1) h60
  rw [hfault, WP.spec_ok] at hfsp
  have hfr : Packets.OptionsFramed (hdr.val.drop 20) :=
    (Packets.optionsFramed_iff_frame_error_none (hdr.val.drop 20) 20).mpr hfsp.1
  have harea : hdr.val.drop 20 = part k.octets 20 (headerLength k.octets - 20) := by
    rw [hval0, ← hoct]; unfold part; rw [List.drop_take]
  obtain ⟨b, hb, hbiff⟩ :=
    Library.ok_of_spec (Packets.is_strict_spec_framed hdr (by rw [hlen0, ← hoct]; exact hw4.1) h60 hfr hfsp.2.2)
  refine ⟨b, hb, fun hbt => (Packets.hasRouteArea_to_hasRoute k.octets (hdr.val.drop 20) 137 harea).mp (hbiff.mp hbt),
    fun _ hnm a => ?_⟩
  have hnext_d : v.Next k (destination k.octets) := view_next_of_not_mine v k hnm (harea ▸ hfr)
  exact ⟨fun ha => Packets.view_next_unique v k ha hnext_d (fun _ => headerLength_le60_of_v4 hv4),
    fun ha => ha ▸ hnext_d⟩

/-- Discharge of `Ways.SourceRouteSpec.next_stop` from `Packets.SeenSpec` for passing IPv4 packets. -/
theorem next_stop_of_seenSpec {D R : Type} {bytes : Slice U8} {seen : header.Seen} {v : View R} {k : Kept}
    (hs : Packets.SeenSpec bytes seen) (hoct : k.octets = seen.octets.val)
    (hv4 : IsV4 k.octets) (hpass : k.Passes)
    (ports : Slice (interface.Port D)) (hdr : Slice U8) (hrel : Ways.PortsAddrsRel ports.val v)
    (hhdr : header.header4 seen.octets = ok hdr) (hf : seen.fault = none) :
    ∃ addr, table.next_stop ports k.source seen.octets = ok addr ∧
      ∀ a, v.Next k a ↔ a = Ways.addrOctets addr := by
  have hwhole : Whole k.octets := hoct ▸ hs.whole
  have hw4 : 20 ≤ headerLength k.octets ∧ headerLength k.octets ≤ k.octets.length := by
    have hw := hwhole; unfold Whole at hw; rw [ite_eq_left hv4] at hw; exact ⟨hw.1, hw.2.1⟩
  have h0 : 0 < seen.octets.length := by show 0 < seen.octets.val.length; rw [← hoct]; omega
  have hle : headerLength seen.octets.val ≤ seen.octets.length := by
    show headerLength seen.octets.val ≤ seen.octets.val.length; rw [← hoct]; exact hw4.2
  obtain ⟨hdr0, hhdr0, _, _, hval0⟩ := Library.ok_of_spec (Packets.header4_eq seen.octets h0 (hoct ▸ hv4) hle)
  obtain rfl := Library.ok_inj (hhdr.symm.trans hhdr0)
  have hfault : options.fault hdr = ok none := hf ▸ hs.v4_fault_eq (hoct ▸ hv4) hdr hhdr
  obtain ⟨hok_hdr, hnd⟩ := options_ok_of_fault_none hwhole hv4 hdr (by rw [hval0, ← hoct]) hfault
  have hsr : ∀ hdr' : Slice U8, hdr'.val = seen.octets.val.take (headerLength k.octets) →
      Effect.Options.SourceRoutesOk hdr' := fun hdr' hval' => by
    have heq : hdr' = hdr := (Slice.eq_iff hdr' hdr).mpr (by rw [hval', hval0, hoct])
    exact Effect.Options.optionsOk_to_sourceRoutesOk hdr' (heq ▸ hok_hdr)
  obtain ⟨addr, hns, _, _, hnext⟩ := Library.ok_of_spec
    (Packets.next_stop_view_next v k ports seen.octets (ownsV4Spec_of_portsAddrsRel hrel k.source)
      hoct.symm hpass hv4 hwhole hsr hnd)
  have hca : Packets.coreAddrOctets addr = Ways.addrOctets addr := by cases addr <;> rfl
  rw [hca] at hnext
  exact ⟨addr, hns, fun a =>
    ⟨fun ha => Packets.view_next_unique v k ha hnext (fun _ => headerLength_le60_of_v4 hv4),
      fun ha => ha ▸ hnext⟩⟩

/-- Full `Ways.SourceRouteSpec` discharged from `Packets.SeenSpec` for passing IPv4 packets. -/
theorem sourceRouteSpec_of_seenSpec_passing {D R : Type} {bytes : Slice U8} {seen : header.Seen}
    {v : View R} {k : Kept} (hs : Packets.SeenSpec bytes seen) (hoct : k.octets = seen.octets.val)
    (hv4 : IsV4 k.octets) (hpass : k.Passes) :
    Ways.SourceRouteSpec (D := D) v k seen where
  fault_wrong := fun octet hf hv4' => fault_wrong_of_seenSpec hs hoct octet hf hv4'
  has_route := fun hdr hhdr hf => has_route_of_seenSpec hs hoct hdr hhdr hf
  is_strict := fun hdr hhdr hf _ => is_strict_of_seenSpec hs hoct hv4 hdr hhdr hf
  next_stop := fun ports hdr hrel hhdr hf _ _ => next_stop_of_seenSpec hs hoct hv4 hpass ports hdr hrel hhdr hf



section PollAdvance

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port (Recorded D))}
  {routesIn : Routes → List RouteBy}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (hPorts : Keeps portRoom portsIn)
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)

include hPorts

private theorem drop_for_limits_and_pre (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {v : View R}
    {pre suf free : List Nat} {a : Nat} {place : queue.Place} {silents : Nat → Prop}
    (hr : QueueViewRel slotsIn s.queue s.read_by_net (pre ++ a :: suf) free silents v.held)
    (hw : WalkCursor (slotsIn s.queue.slots) pre (a :: suf) (some place)) (end_ : table.End)
    {next' : Option queue.Place}
    (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place end_ = ok (next', s')) :
    PortsLimitEq (portsIn s.table.ports) (portsIn s'.table.ports) ∧
    heldOfChain (slotsIn s'.queue.slots) silents pre = heldOfChain (slotsIn s.queue.slots) silents pre := by
  obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
  have hat := Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
  have hslot := Queue.slot_spec hSlots s.queue place.at hat
  obtain ⟨_, _, q2, hrem, hgb, _, _, _, _, hr2, _⟩ := queueViewRel_remove_give_back hSlots s.queue s.read_by_net hr hw
  unfold router.Router.drop_for at hrun; rw [hslot, bind_ok] at hrun
  obtain ⟨t0, hlim0, hdp⟩ : ∃ t0, PortsLimitEq (portsIn s.table.ports) (portsIn t0.ports) ∧
      router.Router.drop_packet portRoom routeRoom slotRoom rule (recording driver) { s with table := t0 } place = ok (next', s') := by
    cases hmade : ((slotsIn s.queue.slots)[place.at.val]'hat).held.is_made with
    | false =>
      simp only [hmade, Bool.false_eq_true, ↓reduceIte] at hrun; obtain ⟨t0, hcnt, hdp⟩ := Library.bind_ok_inv hrun
      exact ⟨t0, table_count_portsLimitEq hPorts routeRoom s.table _ _ hcnt, hdp⟩
    | true => simp only [hmade, ↓reduceIte, bind_ok] at hrun; exact ⟨s.table, portsLimitEq_refl _, hrun⟩
  obtain ⟨t1, hgoes, _, _, _, _, _, _, _⟩ :=
    Table.one_goes_frame hPorts routeRoom t0 ((slotsIn s.queue.slots)[place.at.val]'hat).origin
      (fun ps p => let ⟨n, hn, _⟩ := Effect.Interface.waiting_ok ps p; ⟨n, hn⟩) (fun ps p => interface_at_mut_frame ps p)
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hdp.symm.trans (Effect.Router.drop_packet_ok
    portRoom routeRoom slotRoom rule (recording driver) { s with table := t0 } place hslot hgoes hrem hgb))
  have heq := hr2.held_eq; unfold heldOfChain at heq ⊢; rw [List.map_append] at heq
  exact ⟨portsLimitEq_trans hlim0 (table_one_goes_portsLimitEq hPorts routeRoom t0 _ hgoes), (List.append_inj_left heq (by simp)).symm⟩

private theorem drop_changed_loop_ready_lim (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn) :
    ∀ (k : Nat) (next : Option queue.Place) (s after : router.Router Ports Routes Slots R)
      (steps : Usize) (v : View R) (pre suf free : List Nat) (silents : Nat → Prop),
      suf.length = k → steps.val + suf.length < (slotsIn s.queue.slots).length →
      CorePortsRel PollOwnRel (portsIn s.table.ports) v.ports →
      RouterProofs.Routes.RoutesIndexed v.routes (routesIn s.table.routes) s.table.index → s.table.now = v.now →
      QueueViewRel slotsIn s.queue s.read_by_net (pre ++ suf) free silents v.held →
      WalkCursor (slotsIn s.queue.slots) pre suf next →
      (∀ kp ∈ heldOfChain (slotsIn s.queue.slots) silents pre, ∀ stop found hop gone asked,
        kp.stage = .waits stop found hop gone asked → v.Way kp.source kp.made stop found) →
      router.Router.drop_changed_loop portRoom routeRoom slotRoom rule (recording driver) next s steps = ok after →
      RouterDropFrame portsIn slotsIn s after ∧ PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) ∧
      ∃ waiting' free' held',
        QueueViewRel slotsIn after.queue after.read_by_net waiting' free' silents held' ∧ held'.Sublist v.held ∧
        (∀ kp ∈ held', ∀ stop found hop gone asked,
          kp.stage = .waits stop found hop gone asked → v.Way kp.source kp.made stop found) := by
  intro k; induction k with
  | zero =>
    intro next s after steps v pre suf free silents hk _ _ _ _ hr hw hpre hrun
    have hsuf : suf = [] := List.eq_nil_of_length_eq_zero hk; subst hsuf
    cases hw with
    | done =>
      rw [router.Router.drop_changed_loop.eq_def] at hrun; obtain rfl := Library.ok_inj hrun
      exact ⟨routerDropFrame_refl portsIn slotsIn s, portsLimitEq_refl _, pre, free, v.held,
        by simpa only [List.append_nil] using hr, List.Sublist.refl _,
        fun kp hkp => by rw [hr.held_eq, List.append_nil] at hkp; exact hpre kp hkp⟩
  | succ k ih =>
    intro next s after steps v pre suf free silents hk hbound hpRel hrt hnow hr hw hpre hrun
    cases suf with
    | nil => cases hk
    | cons a suf' =>
      obtain ⟨place, hnext⟩ : ∃ p, next = some p := by cases hw <;> exact ⟨_, rfl⟩
      subst hnext; obtain ⟨rfl, _⟩ := walkCursor_placeIn hw
      rw [router.Router.drop_changed_loop.eq_def] at hrun; dsimp only at hrun
      obtain ⟨n, hlenQ, hnv⟩ := Queue.len_spec hSlots s.queue; rw [hlenQ, bind_ok] at hrun
      have hlt : steps < n := by simp only [List.length_cons] at hbound; scalar_tac
      rw [ite_eq_left hlt] at hrun
      have hat := Queue.chain_lt hr.valid.wait_chain place.at.val (by simp)
      rw [Queue.slot_spec hSlots s.queue place.at hat, bind_ok] at hrun
      set sl := (slotsIn s.queue.slots)[place.at.val]'hat
      obtain ⟨b, hb, hstill⟩ := Ways.table_still_finds_spec hPorts hRoutes s.table
        (corePortsRel_to_portsAddrsRel hpRel) hrt hnow sl.origin sl.held
      rw [hb, bind_ok] at hrun
      obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n (by scalar_tac)
      cases b with
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨next2, haft, hwc2⟩ := walkCursor_after hSlots s.queue s.read_by_net hr.valid hw
        obtain ⟨⟨s1, next1⟩, hpair, h3⟩ := Library.bind_ok_inv hrun
        rw [haft, bind_ok] at hpair; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hpair
        simp only [Std.uncurry_apply_pair, hsteps1, bind_ok] at h3
        have hway_a : v.Way sl.origin sl.held.is_made (Packets.addrOctets sl.held.stop) sl.held.found := by
          rw [← ways_addrOctets_eq_packets]; exact hstill rfl
        exact ih next2 s after steps1 v (pre ++ [place.at.val]) suf' free silents
          (by simpa only [List.length_cons, Nat.succ.injEq] using hk)
          (by simp only [List.length_cons] at hbound; omega) hpRel hrt hnow
          (by simpa only [List.append_assoc, List.singleton_append] using hr) hwc2
          (fun kp hkp stop found hop gone asked hst => by
            unfold heldOfChain at hkp; rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hkp
            rcases hkp with hmem | rfl
            · exact hpre kp hmem stop found hop gone asked hst
            · rw [slotAtKept_of_lt hat] at hst ⊢; simp only [slotKept] at hst ⊢; cases hst; exact hway_a) h3
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨⟨s2, next2⟩, hpair, h3⟩ := Library.bind_ok_inv hrun
        obtain ⟨⟨next2', s2'⟩, hdrop, hok⟩ := Library.bind_ok_inv hpair
        simp only [Std.uncurry_apply_pair] at hok; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok.symm
        simp only [Std.uncurry_apply_pair, hsteps1, bind_ok] at h3
        obtain ⟨hf1, held1, hr1, hw1, hsub1, _⟩ :=
          drop_for_rel portRoom routeRoom slotRoom hPorts hSlots rule (recording driver) s v hr hw .Changed hdrop
        obtain ⟨hlim1, hpre_eq⟩ := drop_for_limits_and_pre portRoom routeRoom slotRoom hPorts rule driver hSlots hr hw .Changed hdrop
        obtain ⟨hf2, hlim2, waiting', free', held', hr2, hsub2, hway2⟩ :=
          ih next2 s2 after steps1 { v with held := held1 } pre suf' _ silents
            (by simpa only [List.length_cons, Nat.succ.injEq] using hk)
            (by rw [hf1.slots_len]; simp only [List.length_cons] at hbound; omega)
            (corePortsRel_of_onlyMeta hpRel hf1.ports_meta) (hf1.routes ▸ hf1.index ▸ hrt)
            (hf1.now.trans hnow) hr1 hw1
            (fun kp hkp stop found hop gone asked hst => by
              rw [hpre_eq] at hkp; exact pollWay_congr (v1 := v) (v2 := { v with held := held1 }) rfl rfl (fun _ _ => rfl)
                (hpre kp hkp stop found hop gone asked hst)) h3
        exact ⟨routerDropFrame_trans hf1 hf2, portsLimitEq_trans hlim1 hlim2, waiting', free', held', hr2,
          hsub2.trans hsub1, fun kp hkp stop found hop gone asked hst =>
            pollWay_congr (v1 := { v with held := held1 }) (v2 := v) rfl rfl (fun _ _ => rfl)
              (hway2 kp hkp stop found hop gone asked hst)⟩

/-- `Router.drop_changed` preserves `RouterDropFrame` and `PortsLimitEq`, drops a sublist
of `v.held`, and establishes `PollWaitingReady` when `.Host` packets already have `gone = 0`. -/
theorem drop_changed_ready_lim (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s after : router.Router Ports Routes Slots R} {v : View R} {waiting free : List Nat} {silents : Nat → Prop}
    (hpRel : CorePortsRel PollOwnRel (portsIn s.table.ports) v.ports)
    (hrt : RouterProofs.Routes.RoutesIndexed v.routes (routesIn s.table.routes) s.table.index) (hnow : s.table.now = v.now)
    (hr : QueueViewRel slotsIn s.queue s.read_by_net waiting free silents v.held)
    (hgone : ∀ k ∈ v.held, ∀ stop found gone asked, k.stage = .waits stop found .Host gone asked → gone = 0)
    (hrun : router.Router.drop_changed portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    RouterDropFrame portsIn slotsIn s after ∧ PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) ∧
    ∃ waiting' free' held', QueueViewRel slotsIn after.queue after.read_by_net waiting' free' silents held' ∧
      held'.Sublist v.held ∧ PollWaitingReady { v with held := held' } := by
  unfold router.Router.drop_changed at hrun
  obtain ⟨firstP, hfirstP, hwc⟩ := walkCursor_first hSlots s.queue s.read_by_net hr.valid
  rw [hfirstP, bind_ok] at hrun; have hlt := hr.valid.waiting_length_lt
  obtain ⟨hf, hlimEq, waiting', free', held', hr', hsub, hway⟩ :=
    drop_changed_loop_ready_lim portRoom routeRoom slotRoom hPorts rule driver hRoutes hSlots
      waiting.length firstP s after 0#usize v [] waiting free silents rfl
      (by change 0 + waiting.length < (slotsIn s.queue.slots).length; omega)
      hpRel hrt hnow hr hwc (fun _ h => by cases h) hrun
  exact ⟨hf, hlimEq, waiting', free', held', hr', hsub, fun k hk stop found hop gone asked hst =>
    ⟨fun hhost => by subst hhost; exact hgone k (hsub.subset hk) stop found gone asked hst,
     pollWay_congr (v1 := v) (v2 := { v with held := held' }) rfl rfl (fun _ _ => rfl) (hway k hk stop found hop gone asked hst)⟩⟩

theorem advance_poll_preserves (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s after : router.Router Ports Routes Slots R} {v : View R} (now : Instant)
    (hwr : v.written = none) (hrel : CoreViewRel portsIn routesIn slotsIn PollOwnRel s v)
    (hready : PollWaitingReady v) (hbase : PollSlotsBaseReady v)
    (hrun : router.Router.advance portRoom routeRoom slotRoom rule (recording driver) s now = ok after) :
    ∃ held2, held2.Sublist v.held ∧ Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn after.table.ports) ∧
      PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) ∧ after.table.limit = s.table.limit ∧
      CoreViewRel portsIn routesIn slotsIn PollOwnRel after { v.at now with held := held2 } ∧
      PollWaitingReady { v.at now with held := held2 } ∧ PollSlotsBaseReady { v.at now with held := held2 } := by
  obtain ⟨b, t, hadv, hfalse, htrue⟩ := Effect.Router.advance_post portRoom routeRoom slotRoom rule (recording driver) s now hrun
  obtain ⟨hb_eq, rfl⟩ := Library.ok_pair_inj (hadv.symm.trans (Ways.advance_matches_at portRoom routeRoom s.table v now hrel.now_eq))
  cases b with
  | false =>
    obtain rfl := hfalse rfl
    have hle_exp : (v.at now).now.micros.val ≤ s.table.expiry.val := by
      have hnd : ¬ (s.table.expiry < (v.at now).now.micros) := fun hlt => by rw [decide_eq_true hlt] at hb_eq; cases hb_eq
      scalar_tac
    have hinf_eq := Ways.inForce_preserved_before_expiry (view_at_now_ge_left v now) hle_exp hrel.expiry_le
    refine ⟨v.held, List.Sublist.refl _, Table.portsOnlyMeta_refl _, portsLimitEq_refl _, rfl,
      ⟨by rw [view_at_ports]; exact hrel.ports_rel, by rw [view_at_routes]; exact hrel.routes_eq, rfl,
       fun r hr e he hinf => by rw [view_at_routes] at hr; rw [hinf_eq r hr] at hinf; exact hrel.expiry_le r hr e he hinf,
       by rw [view_at_rule]; exact hrel.rule_eq,
       by rw [show (v.at now).numbered = v.numbered by unfold View.at; split <;> rfl]; exact hrel.id_eq,
       by rw [view_at_told]; exact hrel.host_limit, hrel.at_hand_lt, hrel.queue_rel,
       by rw [show (v.at now).written = v.written by unfold View.at; split <;> rfl]; exact hrel.written_rel⟩,
      pollWaitingReady_congr (view_at_ports v now).symm (view_at_routes v now).symm (fun r hr => (hinf_eq r hr).symm) rfl hready,
      pollSlotsBaseReady_congr (view_at_ports v now).symm (view_at_routes v now).symm (fun r hr => (hinf_eq r hr).symm) rfl hbase⟩
  | true =>
    obtain ⟨t1, hfe, hdrop⟩ := htrue rfl
    obtain ⟨first, hfe0, hmin, _⟩ := Ways.find_expiry_exact portRoom hRoutes { s.table with now := (v.at now).now }
    obtain rfl := Library.ok_inj (hfe.symm.trans hfe0); obtain ⟨waiting, free, silents, hqrel⟩ := hrel.queue_rel
    obtain ⟨hf, hlimEq, waiting', free', held', hr', hsub, hready'⟩ :=
      drop_changed_ready_lim portRoom routeRoom slotRoom hPorts rule driver hRoutes hSlots
        (s := { s with table := { s.table with now := (v.at now).now, expiry := first } }) (v := v.at now)
        (by rw [view_at_ports]; exact hrel.ports_rel) (by rw [view_at_routes]; exact hrel.routes_eq) rfl
        (by rw [view_at_held]; exact hqrel)
        (fun k hk stop found gone asked hst => by rw [view_at_held] at hk; exact (hready k hk stop found .Host gone asked hst).1 rfl) hdrop
    rw [view_at_held] at hsub
    exact ⟨held', hsub, hf.ports_meta, hlimEq, hf.limit,
      ⟨by rw [view_at_ports]; exact corePortsRel_of_onlyMeta hrel.ports_rel hf.ports_meta,
       by rw [hf.routes, hf.index, view_at_routes]; exact hrel.routes_eq, hf.now,
       fun r hr e he hinf => by rw [hf.expiry]; rw [view_at_routes] at hr; exact hmin r ((hrel.routes_eq.mem_iff r).mpr hr) e he hinf,
       by rw [hf.rule, view_at_rule]; exact hrel.rule_eq,
       by rw [hf.identification, show (v.at now).numbered = v.numbered by unfold View.at; split <;> rfl]; exact hrel.id_eq,
       by rw [hf.limit, view_at_told]; exact hrel.host_limit, hr'.valid.at_hand_lt, ⟨waiting', free', silents, hr'⟩,
       by have hw : (v.at now).written = none := by rw [← hwr]; unfold View.at; split <;> rfl
          have hwr0 := hrel.written_rel; unfold WrittenRel at hwr0 ⊢; dsimp only at hwr0 ⊢; rw [hw]; rw [hwr] at hwr0; exact hf.is_lent.trans hwr0⟩,
      hready', pollSlotsBaseReady_of_sublist_way (v1 := v) (v2 := { v.at now with held := held' })
        (view_at_ports v now).symm hsub (fun k hk stop found hop gone asked hst => (hready' k hk stop found hop gone asked hst).2) hbase⟩

end PollAdvance



/-! ## 1. Unconditional checksum and packet witness construction -/

/-- For any even-length prefix `a` and suffix `b`, there exists a 2-octet checksum `sum` making `a ++ sum ++ b` satisfy `Holds`. -/
theorem holds_exists {a b : Octets} (ha : a.length % 2 = 0) :
    ∃ sum : Octets, sum.length = 2 ∧ Holds (a ++ sum ++ b) := by
  let cs := Wire.internetChecksum (a ++ [0#u8, 0#u8] ++ b); let c0 := Wire.byte (cs / 256); let c1 := Wire.byte cs
  have hlt : cs < 65536 := by unfold cs Wire.internetChecksum; omega
  exact ⟨[c0, c1], rfl, Messages.holds_of_internetChecksum ha (by simp only [c0, c1, Wire.byte_val]; omega)⟩

/-- Unconditional existence of a valid `Icmp` message of length `4 + rest.length + data.length`. -/
theorem icmp_exists (six : Bool) (type code : Nat) (rest data me dest : Octets)
    (hpair : six = true → (me.length + dest.length) % 2 = 0) :
    ∃ message : Octets, message.length = 4 + rest.length + data.length ∧ Icmp six type code rest data me dest message := by
  cases six with
  | false =>
    obtain ⟨sum, hsum2, hholds⟩ := holds_exists (a := [Wire.byte type, Wire.byte code]) (b := rest ++ data) (by simp)
    let msg := [Wire.byte type, Wire.byte code] ++ sum ++ rest ++ data
    exact ⟨msg, by simp only [msg, List.length_append, List.length_cons, List.length_nil, hsum2],
      sum, hsum2, rfl, by simpa only [Bool.false_eq_true, ↓reduceIte, msg, List.append_assoc] using hholds⟩
  | true =>
    let mlen := 4 + rest.length + data.length
    have heven : (pseudo mlen me dest ++ [Wire.byte type, Wire.byte code]).length % 2 = 0 := by
      have hp := hpair rfl; simp only [pseudo, Wire.beBytes, List.length_append, List.length_cons, List.length_nil]; omega
    obtain ⟨sum, hsum2, hholds⟩ := holds_exists (a := pseudo mlen me dest ++ [Wire.byte type, Wire.byte code]) (b := rest ++ data) heven
    let msg := [Wire.byte type, Wire.byte code] ++ sum ++ rest ++ data
    have hmlen : msg.length = mlen := by simp only [msg, mlen, List.length_append, List.length_cons, List.length_nil, hsum2]
    exact ⟨msg, hmlen, sum, hsum2, rfl, by simp only [↓reduceIte, hmlen]; simpa only [msg, List.append_assoc] using hholds⟩

/-- Unconditional existence of a valid `View.Packet4` IPv4 packet of length `20 + message.length` for 4-octet `me` and `dest`. -/
theorem packet4_exists {R : Type} (v : View R) (tos : Nat) (me dest message : Octets) (hme : me.length = 4) (hdest : dest.length = 4) :
    ∃ out : Octets, out.length = 20 + message.length ∧ v.Packet4 tos me dest message out := by
  let pre : Octets := [0x45#u8, Wire.byte tos] ++ Wire.beBytes 2 (20 + message.length) ++ Wire.beBytes 2 (v.numbered + 1) ++ [0#u8, 0#u8, 64#u8, 1#u8]
  have hpre : pre.length = 10 := by simp only [pre, Wire.beBytes, List.length_append, List.length_cons, List.length_nil]
  obtain ⟨sum, hsum2, hholds⟩ := holds_exists (a := pre) (b := me ++ dest) (by omega)
  let hdr := pre ++ sum ++ me ++ dest
  have hhdr_len : hdr.length = 20 := by simp only [hdr, List.length_append, hpre, hsum2, hme, hdest]
  exact ⟨hdr ++ message, by simp only [List.length_append, hhdr_len], sum, hdr, hsum2,
    (by simpa only [hdr, List.append_assoc] using hholds), rfl, by simp only [hdr, pre, List.append_assoc]⟩

private theorem source_dest_len_of_whole {p : Octets} (hw : Whole p) :
    if IsV4 p then (source p).length = 4 ∧ (destination p).length = 4 else (source p).length = 16 ∧ (destination p).length = 16 := by
  by_cases hv4 : IsV4 p <;> (simp only [Whole, hv4, ↓reduceIte] at hw; simp only [hv4, ↓reduceIte])
  · have h20 : 20 ≤ p.length := le_trans hw.1 hw.2.1
    exact ⟨by unfold source part; simp only [hv4, ↓reduceIte, List.length_take, List.length_drop]; omega,
      by unfold destination part; simp only [hv4, ↓reduceIte, List.length_take, List.length_drop]; omega⟩
  · have h40 : 40 ≤ p.length := hw.2.1
    exact ⟨by unfold source part; simp only [hv4, ↓reduceIte, List.length_take, List.length_drop]; omega,
      by unfold destination part; simp only [hv4, ↓reduceIte, List.length_take, List.length_drop]; omega⟩
private theorem header6_length (tos size hops : Nat) {me dest : Octets} (hme : me.length = 16) (hdest : dest.length = 16) :
    (header6 tos size hops me dest).length = 40 := by simp only [header6, Wire.beBytes, List.length_append, List.length_cons, List.length_nil, hme, hdest]
private theorem addrOctets_eq (a : fictionet_core.addresses.Address) : Ways.addrOctets a = Packets.addrOctets a := by cases a <;> rfl

/-! ## 2. Unconditional `View.TellsError` and `View.TellsRedirect` witnesses (`quote := []`) -/

/-- Unconditional `View.TellsError` witness choosing `quote := []` (`28 ≤ 576` for IPv4, `48 ≤ 1280` for IPv6). -/
theorem tellsError_exists {R : Type} {v : View R} {k : Kept} {me : Octets} (hw : Whole k.octets) (hown : v.Own me (source k.octets))
    (hv4 : IsV4 k.octets → ∃ type code rest, rest.length = 4 ∧ v.Error4 k type code rest)
    (hv6 : ¬ IsV4 k.octets → ∃ type code rest, rest.length = 4 ∧ v.Error6 k type code rest) :
    ∃ out : Octets, v.TellsError k out := by
  have hlen := source_dest_len_of_whole hw
  by_cases h4 : IsV4 k.octets <;> simp only [h4, ↓reduceIte] at hlen
  · obtain ⟨type, code, rest, hrest, herr4⟩ := hv4 h4
    obtain ⟨msg, hmlen, hicmp⟩ := icmp_exists false type code rest [] me (source k.octets) (fun h => by cases h)
    obtain ⟨out, hout_len, hpkt4⟩ := packet4_exists v (tos k) me (source k.octets) msg (hown.1.trans hlen.1) hlen.1
    exact ⟨out, me, type, code, rest, [], msg, hown, List.nil_prefix, by simp only [h4, ↓reduceIte]; exact ⟨herr4, hicmp, by simp only [List.length_nil, hrest] at hmlen; omega, hpkt4⟩⟩
  · obtain ⟨type, code, rest, hrest, herr6⟩ := hv6 h4; have hme16 : me.length = 16 := hown.1.trans hlen.1
    obtain ⟨msg, hmlen, hicmp⟩ := icmp_exists true type code rest [] me (source k.octets) (fun _ => by omega)
    let out := header6 0 msg.length 64 me (source k.octets) ++ msg; have hhdr := header6_length 0 msg.length 64 hme16 hlen.1
    exact ⟨out, me, type, code, rest, [], msg, hown, List.nil_prefix, by simp only [h4, ↓reduceIte]; exact ⟨herr6, hicmp, by simp only [out, List.length_append, hhdr]; simp only [List.length_nil, hrest] at hmlen; omega, rfl⟩⟩

private theorem report4Fields_len {rep : message.Report} (hnot : ∀ n, rep ≠ .Redirect n) : (Messages.report4Fields rep).2.2.length = 4 := by
  cases rep with | Redirect n => exact (hnot n rfl).elim | _ => simp only [Messages.report4Fields, Wire.beBytes, List.length_cons, List.length_nil]
private theorem report6Fields_len (rep : message.Report) : (Messages.report6Fields rep).2.2.length = 4 := by
  cases rep <;> simp only [Messages.report6Fields, Wire.beBytes, List.length_cons, List.length_nil]
private theorem reportError_to_v4_ghost {R : Type} {v : View R} {k : Kept} {rep : message.Report}
    (hnot : ∀ n, rep ≠ .Redirect n) (herr : Ways.ReportError v k rep) (hv4 : IsV4 k.octets) :
    v.Error4 k (Messages.report4Fields rep).1 (Messages.report4Fields rep).2.1 (Messages.report4Fields rep).2.2 := by
  cases rep with
  | NoRoute | OutOfHops | NoAnswer | TooBig _ | Refused => simp only [Ways.ReportError, hv4, ↓reduceIte] at herr; exact herr
  | StaysOnLink => exact (herr.1 hv4).elim
  | RouteFailed | OffRoute => exact herr.2
  | Wrong octet => have h4 := herr.2; rw [show Wire.byte octet.val = octet from UScalar.eq_of_val_eq (by unfold Wire.byte; exact Nat.mod_eq_of_lt octet.hBounds)] at h4; exact h4
  | Redirect n => exact (hnot n rfl).elim
private theorem reportError_to_v6_ghost {R : Type} {v : View R} {k : Kept} {rep : message.Report}
    (hnot : ∀ n, rep ≠ .Redirect n) (herr : Ways.ReportError v k rep) (hnv4 : ¬ IsV4 k.octets) :
    v.Error6 k (Messages.report6Fields rep).1 (Messages.report6Fields rep).2.1 (Messages.report6Fields rep).2.2 := by
  cases rep with
  | NoRoute | OutOfHops | NoAnswer | TooBig _ | Refused => simp only [Ways.ReportError, hnv4, ↓reduceIte] at herr; exact herr
  | StaysOnLink => exact herr.2
  | RouteFailed | Wrong _ | OffRoute => exact (hnv4 herr.1).elim
  | Redirect n => exact (hnot n rfl).elim

/-- Corollary of `tellsError_exists` consuming `Ways.ReportError`. -/
theorem tellsError_exists_of_reportError {R : Type} {v : View R} {k : Kept} {me : Octets} {rep : message.Report}
    (hw : Whole k.octets) (hown : v.Own me (source k.octets)) (hnot : ∀ n, rep ≠ .Redirect n) (herr : Ways.ReportError v k rep) :
    ∃ out : Octets, v.TellsError k out :=
  tellsError_exists hw hown (fun hv4 => ⟨_, _, _, report4Fields_len hnot, reportError_to_v4_ghost hnot herr hv4⟩)
    (fun hnv4 => ⟨_, _, _, report6Fields_len rep, reportError_to_v6_ghost hnot herr hnv4⟩)

/-- Unconditional `View.TellsRedirect` witness choosing `quote := []` and `link := []` (`28 ≤ 576` for IPv4, `88 ≤ 1280` for IPv6). -/
theorem tellsRedirect_exists {R : Type} {v : View R} {k : Kept} {hop : rules.Hop} {port : Usize} {me better : Octets}
    (hw : Whole k.octets) (hown : v.Own me (source k.octets)) (hsrc_port : k.source = .Port port) (hout : Out hop port.val better)
    (hbet_len : better.length = (source k.octets).length) (hll6 : ¬ IsV4 k.octets → LinkLocal me) :
    ∃ out : Octets, v.TellsRedirect k hop out := by
  have hlen := source_dest_len_of_whole hw
  by_cases h4 : IsV4 k.octets <;> simp only [h4, ↓reduceIte] at hlen
  · obtain ⟨msg, hmlen, hicmp⟩ := icmp_exists false 5 1 better [] me (source k.octets) (fun h => by cases h)
    obtain ⟨out, hout_len, hpkt4⟩ := packet4_exists v (tos k) me (source k.octets) msg (hown.1.trans hlen.1) hlen.1
    exact ⟨out, me, port, better, [], [], msg, hown, List.nil_prefix, hsrc_port, hout, hbet_len, by simp only [h4, ↓reduceIte]; exact ⟨hicmp, by simp only [List.length_nil, hbet_len, hlen.1] at hmlen; omega, hpkt4⟩⟩
  · have hme16 : me.length = 16 := hown.1.trans hlen.1
    let data : Octets := better ++ destination k.octets ++ [] ++ [4#u8, Wire.byte (0 / 8 + 1)] ++ Wire.beBytes 6 0 ++ []
    have hdata : data.length = 40 := by simp only [data, Wire.beBytes, List.length_append, List.length_cons, List.length_nil, hbet_len, hlen.1, hlen.2]
    obtain ⟨msg, hmlen, hicmp⟩ := icmp_exists true 137 0 (Wire.beBytes 4 0) data me (source k.octets) (fun _ => by omega)
    let out := header6 0 msg.length 255 me (source k.octets) ++ msg; have hhdr := header6_length 0 msg.length 255 hme16 hlen.1
    have hrest4 : (Wire.beBytes 4 0).length = 4 := by simp only [Wire.beBytes, List.length_cons, List.length_nil]
    exact ⟨out, me, port, better, [], [], msg, hown, List.nil_prefix, hsrc_port, hout, hbet_len, by simp only [h4, ↓reduceIte]; exact ⟨hll6 h4, Or.inl trivial, hicmp, by simp only [out, List.length_append, hhdr]; rw [hrest4, hdata] at hmlen; omega, rfl⟩⟩

/-! ## 3. Two-step ghost `Moves` advancing `v.told` and `v.numbered` with zero frames -/

/-- `Step.tells` followed immediately by `Step.drops`, advancing `v.told` and `v.numbered` while emitting `[]`. -/
theorem moves_ghost_tells {R : Type} (rule : rules.Rule R) {v : View R} {before others : List Kept} {k : Kept} {out : Octets}
    (hheld : v.held = before ++ k :: others) (hmay : v.MayTell k) (herr : v.TellsError k out) :
    Moves rule v [] { v with told := v.told ++ [(k.source, v.ms)], numbered := v.numbered + 1, held := before ++ others } := by
  let v1 : View R := { v with told := v.told ++ [(k.source, v.ms)], numbered := v.numbered + 1, held := before ++ [k.message v.now out] ++ others }
  exact moves_trans rule (moves_of_packet rule hheld (Step.tells hmay herr))
    (moves_drop_packet rule (v := v1) (k := k.message v.now out) (by simp only [v1, List.append_assoc, List.singleton_append]))

/-! ## 4. Unconditional 3-way classification of `Table.report` -/

/-- Exact 3-way outcome of `table.Table.report` keeping host `LimitInv`, `TableLimitsInv`, and `identification` in exact lockstep. -/
inductive ReportGhostOutcome {Ports Routes D R : Type}
    (portsIn : Ports → List (interface.Port D)) (t t' : table.Table Ports Routes) (v : View R) (k : Kept)
    (most : Usize) (res : Option Usize) (out' : Array U8 1280#usize) (P : Octets → Prop) : Prop where
  | unchanged : res = none → t'.identification = t.identification → IpLayerQueue.LimitInv t'.limit (Messages.pastTimes .Host v.told) →
      Ways.TableLimitsInv (portsIn t'.ports) t'.limit v.now v.told → ReportGhostOutcome portsIn t t' v k most res out' P
  | ghost : res = none → t'.identification = core.num.U16.wrapping_add t.identification 1#u16 →
      IpLayerQueue.LimitInv t'.limit (Messages.pastTimes .Host (v.told ++ [(k.source, v.ms)])) →
      Ways.TableLimitsInv (portsIn t'.ports) t'.limit v.now (v.told ++ [(k.source, v.ms)]) →
      v.MayTell k → (∃ ghostOut, P ghostOut) → ReportGhostOutcome portsIn t t' v k most res out' P
  | sent (len : Usize) : res = some len → len.val ≤ most.val → len.val ≤ 1280 → t'.identification = core.num.U16.wrapping_add t.identification 1#u16 →
      IpLayerQueue.LimitInv t'.limit (Messages.pastTimes .Host (v.told ++ [(k.source, v.ms)])) →
      Ways.TableLimitsInv (portsIn t'.ports) t'.limit v.now (v.told ++ [(k.source, v.ms)]) →
      v.MayTell k → P (out'.val.take len.val) → ReportGhostOutcome portsIn t t' v k most res out' P
/-- Frame equalities preserved by `table.Table.report`. -/
def TableReportFrame {Ports Routes D : Type} (portsIn : Ports → List (interface.Port D)) (t t' : table.Table Ports Routes) : Prop :=
  Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧ t'.routes = t.routes ∧ t'.now = t.now ∧
  t'.expiry = t.expiry ∧ t'.has_net = t.has_net ∧ t'.waiting = t.waiting ∧ t'.index = t.index
/-- Table-level invariants required by `table_report_ghost_*_spec`. -/
structure TableReportInv {Ports Routes D R : Type} (portsIn : Ports → List (interface.Port D))
    (routesIn : Routes → List RouteBy) (t : table.Table Ports Routes) (v : View R) : Prop where
  ports_rel : Ways.PortsAddrsRel (portsIn t.ports) v
  routes_eq : RouterProofs.Routes.RoutesIndexed v.routes (routesIn t.routes) t.index
  now_eq : t.now = v.now
  link_mtu : Ways.LinkMtuSpec (portsIn t.ports) v
  limits : Ways.TableLimitsInv (portsIn t.ports) t.limit v.now v.told
  host_limit : IpLayerQueue.LimitInv t.limit (Messages.pastTimes .Host v.told)

section TableReportGhost

variable {Ports Routes D R : Type} {portRoom : room.Room Ports (interface.Port D)} {portsIn : Ports → List (interface.Port D)}
  {routeRoom : room.Room Routes RouteBy} {routesIn : Routes → List RouteBy} {v : View R}

private theorem at_mut_frame_ok (s : Slice (interface.Port D)) (p : Usize) :
    ∃ o at_back, interface.at_mut s p = ok (o, at_back) ∧ Table.AtMutFrame s p o at_back := by
  obtain ⟨o, back, hmut, hcur, hrest⟩ := Effect.Interface.at_mut_ok s p
  exact ⟨o, back, hmut, fun o' => (hrest o').1, fun o' j hj => (hrest o').2.2 j hj, fun o' => (hrest o').2.1, hcur⟩

private theorem may_tell_host_limit (hPorts : Keeps portRoom portsIn) {t t1 : table.Table Ports Routes} {from_ : rules.Origin} {b : Bool}
    (hnow : t.now = v.now) (hlim : IpLayerQueue.LimitInv t.limit (Messages.pastTimes .Host v.told)) (hmono : t.limit.last.val / 100 ≤ v.ms / 100)
    (hrun : table.Table.may_tell portRoom routeRoom t from_ = ok (b, t1)) :
    (b = false → IpLayerQueue.LimitInv t1.limit (Messages.pastTimes .Host v.told)) ∧
    (b = true → IpLayerQueue.LimitInv t1.limit (Messages.pastTimes .Host (v.told ++ [(from_, v.ms)]))) := by
  obtain ⟨ms, hms_ok, hms_eq⟩ := Ways.now_ms_eq_view_ms portRoom routeRoom t v hnow
  unfold table.Table.may_tell at hrun; rw [hms_ok, bind_ok] at hrun
  cases from_ with
  | Host =>
    dsimp only at hrun; obtain ⟨b0, l0, hpost⟩ := IpLayerQueue.limit_take_spec t.limit (Messages.pastTimes .Host v.told) ms hlim (by rw [hms_eq]; exact hmono)
    rw [hpost.run, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    exact ⟨fun hf => (hpost.allowed_false hf).1, (fun ht => by rw [Messages.pastTimes_append_same, ← hms_eq]; exact (hpost.allowed_true ht).1)⟩
  | Port port =>
    dsimp only at hrun; obtain ⟨_, _, o, _, _, _, _, _, hpm, _⟩ := Table.port_mut_frame hPorts routeRoom t port (fun s' => at_mut_frame_ok s' port)
    rw [hpm, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
    have hother : Messages.pastTimes .Host (v.told ++ [(.Port port, v.ms)]) = Messages.pastTimes .Host v.told := Messages.pastTimes_append_other (fun h => by cases h) v.told v.ms
    cases o with
    | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun; exact ⟨fun _ => hlim, (fun h => by cases h)⟩
    | some _ => dsimp only at hrun; obtain ⟨⟨_, _⟩, _, hok⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at hok; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok; exact ⟨fun _ => hlim, (fun _ => by rw [hother]; exact hlim)⟩

private theorem kindsPredTotal : Effect.Header.KindsPredTotal where
  is_unicast := fun a => let ⟨b, hb, _⟩ := Packets.is_unicast_spec a; ⟨b, hb⟩
  is_v4 := fun a => let ⟨b, hb, _⟩ := Ways.kindsSpec.is_v4 a; ⟨b, hb⟩
  is_link_local := fun a => let ⟨b, hb, _⟩ := Ways.kindsSpec.is_link_local a; ⟨b, hb⟩

private theorem table_report_ghost_core (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    {t : table.Table Ports Routes} (hinv : TableReportInv portsIn routesIn t v)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    {k : Kept} {from_ : rules.Origin} (hsrc : k.source = from_) (hfirst : k.made = false) (hbefore : ¬ k.silent)
    (hoct : k.octets = seen.octets.val) (report : message.Report) (most : Usize) (out : Array U8 1280#usize) (P : Octets → Prop)
    (hGhost : ∀ (hop : rules.Hop) (src : fictionet_core.addresses.Address),
      table.Table.teller portRoom routeRoom t from_ hop seen.source report = ok (some src) → ∃ ghostOut, P ghostOut)
    (hWrite : ∀ (hop : rules.Hop) (src : fictionet_core.addresses.Address) (mtu : Usize),
      table.Table.teller portRoom routeRoom t from_ hop seen.source report = ok (some src) →
      message.write seen.octets report (src, seen.source) mtu (core.num.U16.wrapping_add t.identification 1#u16) out
        ⦃ res => ∀ len, res.1 = some len → len.val ≤ 1280 ∧ P (res.2.val.take len.val) ⦄) :
    ∃ (res : Option Usize) (t' : table.Table Ports Routes) (out' : Array U8 1280#usize),
      table.Table.report portRoom routeRoom t from_ seen report most out = ok (res, t', out') ∧
      TableReportFrame portsIn t t' ∧ ReportGhostOutcome portsIn t t' v k most res out' P := by
  have hrefl : TableReportFrame portsIn t t := ⟨Table.portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨bm, hbm⟩ := Table.may_be_told_ok hPorts routeRoom t seen
    (let ⟨b, hb, _⟩ := Library.ok_of_spec (Effect.Header.may_be_told_spec kindsPredTotal seen hs.valid); ⟨b, hb⟩)
    (fun s p a => Effect.Interface.broadcasts_ok Effect.Interface.kindsTotal s p a)
  unfold table.Table.report; rw [hbm, bind_ok]
  cases bm with
  | false => exact ⟨none, t, out, rfl, hrefl, .unchanged rfl rfl hinv.host_limit hinv.limits⟩
  | true =>
    simp only [↓reduceIte]
    have hmayReport : v.MayReport k.octets := by
      rw [hoct]; refine Messages.table_may_be_told_implies_mayReport v t seen ?_ hs.valid hs.whole hs.source_eq.symm hs.dest_eq.symm hbm
      intro a hba; obtain ⟨o, ho, _, hnone⟩ := Ways.table_broadcast_port_spec Ways.kindsSpec hPorts routeRoom t hinv.ports_rel a
      rw [ho] at hba; exact hnone.mp (Library.ok_inj hba)
    obtain ⟨w, hw, _, _⟩ := Ways.table_way_spec hPorts hRoutes t hinv.ports_rel hinv.routes_eq hinv.now_eq from_ true seen.source
    rw [hw, bind_ok]
    cases w with
    | NoRoute | Never => exact ⟨none, t, out, rfl, hrefl, .unchanged rfl rfl hinv.host_limit hinv.limits⟩
    | Hop hop =>
      obtain ⟨ot, hot, _⟩ := Ways.table_teller_spec (routeRoom := routeRoom) hPorts t hinv.ports_rel from_ hop seen.source report
      dsimp only; rw [hot, bind_ok]
      cases ot with
      | none => exact ⟨none, t, out, rfl, hrefl, .unchanged rfl rfl hinv.host_limit hinv.limits⟩
      | some src =>
        obtain ⟨mtu, hmtu, _⟩ := Ways.table_mtu_by_spec (routeRoom := routeRoom) hPorts t hinv.ports_rel hinv.link_mtu hop most
        obtain ⟨bt, t1, hmt, hmeta, hrt, hnw, hex, hhn, hwt, hid1, hlim_stay, hlim_adv⟩ :=
          Ways.table_may_tell_spec (routeRoom := routeRoom) hPorts t hinv.now_eq hinv.limits from_
        obtain ⟨hhost_false, hhost_true⟩ := may_tell_host_limit hPorts hinv.now_eq hinv.host_limit hinv.limits.1.2 hmt
        have hfr1 : TableReportFrame portsIn t t1 := ⟨hmeta, hrt, hnw, hex, hhn, hwt, Effect.Router.table_may_tell_index hmt⟩
        dsimp only; rw [hmtu, bind_ok, hmt, bind_ok, uncurry_apply_pair]
        cases bt with
        | false => exact ⟨none, t1, out, rfl, hfr1, .unchanged rfl hid1 (hhost_false rfl) hlim_stay⟩
        | true =>
          simp only [↓reduceIte, lift, bind_ok]; obtain ⟨hlim_next, hrate⟩ := hlim_adv rfl
          have hmay : v.MayTell k := ⟨hfirst, hbefore, hmayReport, hsrc ▸ hrate⟩
          have hhost_next : IpLayerQueue.LimitInv t1.limit (Messages.pastTimes .Host (v.told ++ [(k.source, v.ms)])) := hsrc ▸ hhost_true rfl
          have hlim_k : Ways.TableLimitsInv (portsIn t1.ports) t1.limit v.now (v.told ++ [(k.source, v.ms)]) := hsrc ▸ hlim_next
          obtain ⟨⟨o1, out1⟩, hwr, hwr_post⟩ := Library.ok_of_spec (hWrite hop src mtu hot)
          rw [hid1, hwr, bind_ok, uncurry_apply_pair]
          cases o1 with
          | none => exact ⟨none, { t1 with identification := core.num.U16.wrapping_add t.identification 1#u16 }, out1, rfl, hfr1, .ghost rfl rfl hhost_next hlim_k hmay (hGhost hop src hot)⟩
          | some len =>
            dsimp only
            by_cases hle : len <= most
            · obtain ⟨hle1280, hp⟩ := hwr_post len rfl
              exact ⟨some len, { t1 with identification := core.num.U16.wrapping_add t.identification 1#u16 }, out1, (by rw [ite_eq_left hle]), hfr1, .sent len rfl (by scalar_tac) hle1280 rfl hhost_next hlim_k hmay hp⟩
            · exact ⟨none, { t1 with identification := core.num.U16.wrapping_add t.identification 1#u16 }, out1, (by rw [ite_eq_right hle]), hfr1, .ghost rfl rfl hhost_next hlim_k hmay (hGhost hop src hot)⟩

/-- Unconditional 3-way `Table.report` specification for any non-Redirect error. -/
theorem table_report_ghost_error_spec (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    {t : table.Table Ports Routes} (hinv : TableReportInv portsIn routesIn t v)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    {k : Kept} {from_ : rules.Origin} (hsrc : k.source = from_) (hfirst : k.made = false) (hbefore : ¬ k.silent)
    (hoct : k.octets = seen.octets.val) (report : message.Report) (hnot_redir : ∀ n, report ≠ .Redirect n) (herr : Ways.ReportError v k report)
    (hid : IsV4 k.octets → (core.num.U16.wrapping_add t.identification 1#u16).val = (v.numbered + 1) % 65536)
    (most : Usize) (out : Array U8 1280#usize) :
    ∃ (res : Option Usize) (t' : table.Table Ports Routes) (out' : Array U8 1280#usize),
      table.Table.report portRoom routeRoom t from_ seen report most out = ok (res, t', out') ∧
      TableReportFrame portsIn t t' ∧ ReportGhostOutcome portsIn t t' v k most res out' (v.TellsError k) := by
  have h20 := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid
  have hsrc_eq : Packets.addrOctets seen.source = source k.octets := hoct.symm ▸ hs.source_eq
  have hown_of : ∀ hop src, table.Table.teller portRoom routeRoom t from_ hop seen.source report = ok (some src) →
      v.Own (Packets.addrOctets src) (source k.octets) := fun hop src hot => by
    obtain ⟨ot, hot', hsp⟩ := Ways.table_teller_spec (routeRoom := routeRoom) hPorts t hinv.ports_rel from_ hop seen.source report
    rw [hot'] at hot; obtain rfl := (Library.ok_inj hot).symm
    have hown := (hsp src rfl).1 hnot_redir; rw [← addrOctets_eq, ← hsrc_eq, ← addrOctets_eq]; exact hown
  refine table_report_ghost_core hPorts hRoutes hinv hs hsrc hfirst hbefore hoct report most out (v.TellsError k)
    (fun hop src hot => tellsError_exists_of_reportError (hoct.symm ▸ hs.whole) (hown_of hop src hot) hnot_redir herr)
    (fun hop src mtu hot => Messages.message_write_error_spec v k seen.octets report src seen.source mtu
      (core.num.U16.wrapping_add t.identification 1#u16) out hnot_redir hoct.symm (by omega) (hown_of hop src hot)
      hsrc_eq (hoct.symm ▸ hs.is_v4_iff) hid (reportError_to_v4_ghost hnot_redir herr) (reportError_to_v6_ghost hnot_redir herr))

/-- Unconditional 3-way `Table.report` specification for `.Redirect better`. -/
theorem table_report_ghost_redirect_spec (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    {t : table.Table Ports Routes} (hinv : TableReportInv portsIn routesIn t v)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    {k : Kept} {from_ : rules.Origin} (hsrc : k.source = from_) (hfirst : k.made = false) (hbefore : ¬ k.silent)
    (hoct : k.octets = seen.octets.val) (hop : rules.Hop) (port : Usize) (better : message.Neighbor)
    (hsrc_port : k.source = .Port port) (hout_hop : Out hop port.val (Ways.addrOctets better.address))
    (hbet_len : (Ways.addrOctets better.address).length = (source k.octets).length)
    (hmac6 : ¬ IsV4 k.octets → ∀ mac, better.hardware = some mac → v.Reaches port.val (Ways.addrOctets better.address) mac.val)
    (hid : IsV4 k.octets → (core.num.U16.wrapping_add t.identification 1#u16).val = (v.numbered + 1) % 65536)
    (most : Usize) (out : Array U8 1280#usize) :
    ∃ (res : Option Usize) (t' : table.Table Ports Routes) (out' : Array U8 1280#usize),
      table.Table.report portRoom routeRoom t from_ seen (.Redirect better) most out = ok (res, t', out') ∧
      TableReportFrame portsIn t t' ∧ ReportGhostOutcome portsIn t t' v k most res out' (v.TellsRedirect k hop) := by
  have h20 := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid
  have hsrc_eq : Packets.addrOctets seen.source = source k.octets := hoct.symm ▸ hs.source_eq
  have hblen_src : (Ways.addrOctets better.address).length = (Ways.addrOctets seen.source).length := by rw [hbet_len, ← hsrc_eq, addrOctets_eq]
  have hsrc16 : ¬ IsV4 k.octets → (Ways.addrOctets seen.source).length = 16 := fun hnv4 => by
    have hlen := source_dest_len_of_whole (hoct.symm ▸ hs.whole); simp only [hnv4, ↓reduceIte] at hlen; rw [addrOctets_eq, hsrc_eq]; exact hlen.1
  have htel_of : ∀ hop0 src, table.Table.teller portRoom routeRoom t from_ hop0 seen.source (.Redirect better) = ok (some src) →
      v.Own (Packets.addrOctets src) (source k.octets) ∧ (¬ IsV4 k.octets → LinkLocal (Packets.addrOctets src)) := fun hop0 src hot => by
    obtain ⟨ot, hot', hsp⟩ := Ways.table_teller_spec (routeRoom := routeRoom) hPorts t hinv.ports_rel from_ hop0 seen.source (.Redirect better)
    rw [hot'] at hot; obtain rfl := (Library.ok_inj hot).symm; obtain ⟨hown, hll16⟩ := (hsp src rfl).2 better rfl hblen_src
    exact ⟨by rw [← addrOctets_eq, ← hsrc_eq, ← addrOctets_eq]; exact hown, (fun hnv4 => by rw [← addrOctets_eq]; exact hll16 (hsrc16 hnv4))⟩
  refine table_report_ghost_core hPorts hRoutes hinv hs hsrc hfirst hbefore hoct (.Redirect better) most out (v.TellsRedirect k hop)
    (fun hop0 src hot => let ⟨hown, hll⟩ := htel_of hop0 src hot
      tellsRedirect_exists (hoct.symm ▸ hs.whole) hown hsrc_port hout_hop hbet_len hll)
    (fun hop0 src mtu hot => let ⟨hown, hll⟩ := htel_of hop0 src hot
      Messages.message_write_redirect_spec v k hop port seen.octets better src seen.source mtu
        (core.num.U16.wrapping_add t.identification 1#u16) out hoct.symm (by omega) hown hsrc_eq hsrc_port
        (by rw [← addrOctets_eq]; exact hout_hop) (by rw [← addrOctets_eq]; exact hbet_len)
        (hoct.symm ▸ hs.is_v4_iff) hid hll (fun hnv4 mac hmac => by rw [← addrOctets_eq]; exact hmac6 hnv4 mac hmac))

end TableReportGhost
end RouterProofs.Contained.Top
