import RouterProofs.Contained.Link.PlacesUpCleanArrive
import RouterProofs.Contained.Link.PlacesUpClean

/-! # `PlacesOwedUpInvWith .backed` preservation across Ethernet `Link::arrive`

Proves `placesOwedUpInv_arrive`: on Ethernet `Places` links, `Link::arrive`
preserves `PlacesOwedUpInvWith .backed` whenever `OwedUpNoUnreach` and
`NoDueFailV6` hold. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

private theorem placesOwedUpInv_of_noUnreach_fields {R : Type} {p : Nat} {v : View R} {l l' : PLink}
    (hou : PlacesOwedUpInvWith .backed p v l) (hnu : OwedUpNoUnreach placesMem l)
    (e1 : l'.owed_up = l.owed_up) (e2 : l'.owed_up_start = l.owed_up_start)
    (e3 : l'.owed_up_len = l.owed_up_len) :
    PlacesOwedUpInvWith .backed p v l' := by
  intro k hk item hget
  rw [e1, e2] at hget; rw [e3] at hk
  cases item with
  | Unreachable4 _ | Unreachable _ => exact False.elim (owedUpNoUnreach_iff.mp hnu k hk _ hget)
  | NoSource addr => exact hou k hk (.NoSource addr) hget
  | Address _ | Parameters _ | GivenUp _ => trivial

private theorem placesOwedUpInv_found_duplicate {R : Type} {p : Nat} {v : View R}
    {s s' : PLink} {at_ : Usize}
    (hinv : PlacesLinkInv s) (hou : PlacesOwedUpInvWith .backed p v s) (hnu : OwedUpNoUnreach placesMem s)
    (h : discovery.Link.found_duplicate placesMem s at_ = ok s') :
    PlacesOwedUpInvWith .backed p v s' := by
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨⟨_, s1⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj h
  have h1 : PlacesOwedUpInvWith .backed p v s1 := by
    refine (places_owe_up_non_unreach_preserves ?_ trivial howe).2 ?_
    · exact Top.placesLinkInv_copy hinv
    · exact hou
  have hnu1 : OwedUpNoUnreach placesMem s1 := by
    refine (places_owe_up_non_unreach_preserves ?_ trivial howe).1 ?_
    · exact Top.placesLinkInv_copy hinv
    · exact hnu
  exact placesOwedUpInv_of_noUnreach_fields h1 hnu1 rfl rfl rfl

private theorem placesOwedUpInv_prune_owed {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hou : PlacesOwedUpInvWith .backed p v s) (hnu : OwedUpNoUnreach placesMem s)
    (hndf : NoDueFailV6 placesMem v.ms s) (hnow_le : now.val ≤ v.ms)
    (hrun : discovery.Link.prune_owed placesMem s now = ok s') :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧
    PlacesOwedUpInvWith .backed p v s' ∧ OwedUpNoUnreach placesMem s' ∧ NoDueFailV6 placesMem v.ms s' := by
  rw [LinkEffect.prune_owed_eq] at hrun
  obtain ⟨st, hst, hexp⟩ := Library.bind_ok_inv hrun
  have hst' : PlacesLinkStateRel p set v st ∧ st.medium = .Ethernet ∧
      PlacesOwedUpInvWith .backed p v st ∧ OwedUpNoUnreach placesMem st ∧ NoDueFailV6 placesMem v.ms st := by
    split at hst
    · obtain ⟨hr1, he1, _⟩ := places_timers_eth_preserves h heth hst hnow_le
      obtain ⟨hnu1, hndf1, _⟩ := places_timers_noUnreach h.inv h.extra hnow_le hnu hndf hst
      exact ⟨hr1, he1, placesOwedUpInv_timers h heth hou (fun hc => by cases hc) hnow_le hst, hnu1, hndf1⟩
    · obtain rfl := Library.ok_inj hst; exact ⟨h, heth, hou, hnu, hndf⟩
  obtain ⟨hr2, he2, _⟩ := places_expire_anycast_owed_eth_preserves hst'.1 hst'.2.1 hexp
  have hk := LinkEffect.expire_anycast_owed_keeps_parts placesMem hexp
  exact ⟨hr2, he2,
    placesOwedUpInv_of_noUnreach_fields hst'.2.2.1 hst'.2.2.2.1 hk.owed_up hk.owed_up_start hk.owed_up_len,
    owedUpNoUnreach_iff.mpr (by rw [hk.owed_up, hk.owed_up_start, hk.owed_up_len]; exact owedUpNoUnreach_iff.mp hst'.2.2.2.1),
    noDueFailV6_iff.mpr (by rw [congrArg nd.Nd.cache hk.nd]; exact noDueFailV6_iff.mp hst'.2.2.2.2)⟩

private theorem placesOwedUpInv_advertised {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {target : U128} {flags : Bool × Bool × Bool}
    {tlla : Option (Std.Array U8 6#usize)}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hou : PlacesOwedUpInvWith .backed p v s) (hnu : OwedUpNoUnreach placesMem s)
    (hrun : discovery.Link.advertised placesMem s now target flags tlla = ok s') :
    PlacesOwedUpInvWith .backed p v s' := by
  have hna : ∀ (r sol ov : Bool) (hcf : Result discovery.Confirmed),
      (do
        let before ← nd.Nd.entry placesMem s.nd target
        let (after1, actions) ← nd.na_update r sol ov tlla before
        let confirmed ← hcf
        discovery.Link.apply6 placesMem s now target after1 actions confirmed) = ok s' →
      PlacesOwedUpInvWith .backed p v s' := by
    intro r sol ov hcf h1
    obtain ⟨before, _, h1⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨_, act⟩, hupd, h1⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h1
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
    have hno_u : act.queued ≠ .Unreachable := by
      unfold nd.na_update at hupd
      cases before with
      | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hupd; simp [LinkEffect.no_actions_eq]
      | some b =>
        dsimp only at hupd
        obtain ⟨⟨_, _⟩, _, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
        obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd
        obtain ⟨⟨_, _⟩, hrc, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
        cases hbrc : b.reach with
        | Incomplete =>
          rw [hbrc] at hrc; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrc
          simp only [↓reduceIte] at hupd; unfold nd.na_incomplete at hupd
          cases tlla with
          | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hupd; simp [LinkEffect.no_actions_eq]
          | some _ =>
            dsimp only at hupd; obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd
            obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hupd
            intro hc0; cases hc0
        | Reachable | Stale | Delay | Probe =>
          rw [hbrc] at hrc; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrc
          simp only [Bool.false_eq_true, ↓reduceIte] at hupd; unfold nd.na_complete at hupd
          obtain ⟨⟨_, _⟩, _, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          obtain ⟨⟨_, _⟩, _, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          obtain ⟨act1, hact1, hupd⟩ := Library.bind_ok_inv hupd
          have hno1 : act1.queued ≠ .Unreachable := by
            split at hact1 <;> (obtain rfl := Library.ok_inj hact1; simp [LinkEffect.no_actions_eq])
          obtain ⟨⟨_, _⟩, _, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          obtain ⟨⟨_, _⟩, _, hupd⟩ := Library.bind_ok_inv hupd; simp only [Std.uncurry_apply_pair] at hupd
          split at hupd
          · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hupd; exact hno1
          · obtain ⟨_, _, hupd⟩ := Library.bind_ok_inv hupd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hupd; exact hno1
    exact placesOwedUpInv_apply6 h heth hou (fun hc => absurd hc hno_u)
      (fun _ _ k hk hg => owedUpNoUnreach_iff.mp hnu k hk (.Unreachable target) hg)
      (fun hc => by cases hc) h1
  unfold discovery.Link.advertised at hrun
  obtain ⟨at', _, hrun⟩ := Library.bind_ok_inv hrun
  rcases flags with ⟨r, sol, ov⟩
  by_cases hlt : at' < s.nd.own_len
  · rw [ite_eq_left hlt] at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨⟨_, b0⟩, _, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    cases b0 with
    | true => simp only [↓reduceIte] at hrun; exact placesOwedUpInv_found_duplicate h.inv hou hnu hrun
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain ⟨b1, _, hrun⟩ := Library.bind_ok_inv hrun
      cases b1 with
      | true => simp only [↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun; exact hou
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrun; exact hna r sol ov _ hrun
  · rw [ite_eq_right hlt] at hrun; exact hna r sol ov _ hrun

/-- Ethernet `Link::arrive` preserves `PlacesOwedUpInvWith .backed`. -/
theorem placesOwedUpInv_arrive {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {below : fictionet_interface_frames.Wire (Slice U8)} {a}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hou : PlacesOwedUpInvWith .backed p v s) (hnu : OwedUpNoUnreach placesMem s)
    (hndf : NoDueFailV6 placesMem v.ms s)
    (hnow_le : s.now.val ≤ v.ms) (hms : now.val = v.ms)
    (hrun : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      placesMem s now below = ok (a, s')) :
    PlacesOwedUpInvWith .backed p v s' := by
  have hclient : ∀ {s1 : PLink} {src : Std.Array U8 6#usize} {kind : U16}
      {cast : fictionet_interface_packets.LinkCast} {bytes : Slice U8},
      PlacesLinkStateRel p set v s1 → s1.medium = .Ethernet →
      s1.now.val ≤ v.ms → PlacesOwedUpInvWith .backed p v s1 →
      OwedUpNoUnreach placesMem s1 → NoDueFailV6 placesMem v.ms s1 →
      Link.client placesMem s1 src kind cast bytes = ok (a, s') →
      PlacesOwedUpInvWith .backed p v s' := by
    intro s1 src kind cast bytes h1 hm1 hn1 hou1 hnu1 hndf1 hcli
    unfold Link.client at hcli
    obtain ⟨bown, _, hcli⟩ := Library.bind_ok_inv hcli
    cases bown with
    | true => simp only [↓reduceIte] at hcli; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hou1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcli
      obtain ⟨o, _, hcli⟩ := Library.bind_ok_inv hcli
      cases o with
      | none =>
        dsimp only at hcli
        split at hcli
        · obtain ⟨s2, ha, hcli⟩ := Library.bind_ok_inv hcli; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli
          unfold Link.arp_frame at ha
          obtain ⟨sl0, hsl0, ha⟩ := Library.bind_ok_inv ha
          change Array.Insts.CoreConvertAsRefSlice.as_ref s1.owed = ok sl0 at hsl0
          rw [LinkLayerState.array_as_ref_eq] at hsl0; obtain rfl := Library.ok_inj hsl0
          obtain ⟨sA, hsA, ha⟩ := Library.bind_ok_inv ha
          have hA : PlacesOwedUpInvWith .backed p v sA ∧ OwedUpNoUnreach placesMem sA := by
            split at hsA
            · obtain ⟨st, hst, hpr⟩ := Library.bind_ok_inv hsA
              have hst' : PlacesLinkStateRel p set v st ∧ st.medium = .Ethernet ∧
                  PlacesOwedUpInvWith .backed p v st ∧ OwedUpNoUnreach placesMem st ∧ NoDueFailV6 placesMem v.ms st := by
                split at hst
                · obtain ⟨hr1, he1, _⟩ := places_timers_eth_preserves h1 hm1 hst hn1
                  obtain ⟨hnu', hndf', _⟩ := places_timers_noUnreach h1.inv h1.extra hn1 hnu1 hndf1 hst
                  exact ⟨hr1, he1, placesOwedUpInv_timers h1 hm1 hou1 (fun hc => by cases hc) hn1 hst, hnu', hndf'⟩
                · obtain rfl := Library.ok_inj hst; exact ⟨h1, hm1, hou1, hnu1, hndf1⟩
              obtain ⟨_, _, houA, hnuA, _⟩ := placesOwedUpInv_prune_owed hst'.1 hst'.2.1 hst'.2.2.1 hst'.2.2.2.1 hst'.2.2.2.2 hn1 hpr
              exact ⟨houA, hnuA⟩
            · obtain rfl := Library.ok_inj hsA; exact ⟨hou1, hnu1⟩
          obtain ⟨_, _, ha⟩ := Library.bind_ok_inv ha
          dsimp only at ha
          split at ha
          · obtain ⟨_, _, ha⟩ := Library.bind_ok_inv ha
            split at ha
            · obtain rfl := Library.ok_inj ha; exact hA.1
            · obtain ⟨e1, e2, e3, _, _⟩ := places_arp_upClean (ms := v.ms) ha
              exact placesOwedUpInv_of_noUnreach_fields hA.1 hA.2 e1 e2 e3
          · obtain ⟨e1, e2, e3, _, _⟩ := places_arp_upClean (ms := v.ms) ha
            exact placesOwedUpInv_of_noUnreach_fields hA.1 hA.2 e1 e2 e3
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hou1
      | some _ =>
        dsimp only at hcli
        split at hcli
        · obtain ⟨bdis, _, hcli⟩ := Library.bind_ok_inv hcli
          cases bdis with
          | true => simp only [↓reduceIte] at hcli; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hou1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcli
            obtain ⟨⟨_, s2⟩, hd, hcli⟩ := Library.bind_ok_inv hcli; simp only [Std.uncurry_apply_pair] at hcli
            have hdisc : PlacesOwedUpInvWith .backed p v s2 := by
              unfold discovery.Link.discovery at hd
              obtain ⟨bdis2, _, hd⟩ := Library.bind_ok_inv hd
              cases bdis2 with
              | true => simp only [↓reduceIte] at hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hou1
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hd
                obtain ⟨o2, _, hd⟩ := Library.bind_ok_inv hd
                cases o2 with
                | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hou1
                | some _ =>
                  dsimp only at hd; obtain ⟨sA, hsA, hd⟩ := Library.bind_ok_inv hd
                  have hA : PlacesLinkStateRel p set v sA ∧ sA.medium = .Ethernet ∧
                      PlacesOwedUpInvWith .backed p v sA ∧ OwedUpNoUnreach placesMem sA ∧ NoDueFailV6 placesMem v.ms sA := by
                    split at hsA
                    · obtain ⟨hr1, he1, _⟩ := places_timers_eth_preserves h1 hm1 hsA hn1
                      obtain ⟨hnu', hndf', _⟩ := places_timers_noUnreach h1.inv h1.extra hn1 hnu1 hndf1 hsA
                      exact ⟨hr1, he1, placesOwedUpInv_timers h1 hm1 hou1 (fun hc => by cases hc) hn1 hsA, hnu', hndf'⟩
                    · obtain rfl := Library.ok_inj hsA; exact ⟨h1, hm1, hou1, hnu1, hndf1⟩
                  obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                  obtain ⟨⟨_, _⟩, _, hd⟩ := Library.bind_ok_inv hd
                  simp only [Std.uncurry_apply_pair] at hd
                  obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                  split at hd
                  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hA.2.2.1
                  · obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                    obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                    obtain ⟨_, _, hd⟩ := Library.bind_ok_inv hd
                    obtain ⟨ord, _, hd⟩ := Library.bind_ok_inv hd
                    cases ord with
                    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hA.2.2.1
                    | some rd =>
                      dsimp only at hd; obtain ⟨sB, hsB, hd⟩ := Library.bind_ok_inv hd
                      have hB : PlacesLinkStateRel p set v sB ∧ sB.medium = .Ethernet ∧
                          PlacesOwedUpInvWith .backed p v sB ∧ OwedUpNoUnreach placesMem sB ∧ NoDueFailV6 placesMem v.ms sB := by
                        split at hsB
                        · obtain ⟨hrB, heB, _⟩ := places_expire_anycast_owed_eth_preserves hA.1 hA.2.1 hsB
                          have hk := LinkEffect.expire_anycast_owed_keeps_parts placesMem hsB
                          exact ⟨hrB, heB,
                            placesOwedUpInv_of_noUnreach_fields hA.2.2.1 hA.2.2.2.1 hk.owed_up hk.owed_up_start hk.owed_up_len,
                            owedUpNoUnreach_iff.mpr (by rw [hk.owed_up, hk.owed_up_start, hk.owed_up_len]; exact owedUpNoUnreach_iff.mp hA.2.2.2.1),
                            noDueFailV6_iff.mpr (by rw [congrArg nd.Nd.cache hk.nd]; exact noDueFailV6_iff.mp hA.2.2.2.2)⟩
                        · obtain rfl := Library.ok_inj hsB; exact hA
                      cases hrh : rd.header with
                      | RouterSolicitation =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hrs, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        unfold discovery.Link.router_solicited at hrs
                        obtain ⟨_, _, hrs⟩ := Library.bind_ok_inv hrs
                        split at hrs
                        · obtain rfl := Library.ok_inj hrs; exact hB.2.2.1
                        · obtain ⟨_, _, hrs⟩ := Library.bind_ok_inv hrs
                          obtain ⟨o1, _, hrs⟩ := Library.bind_ok_inv hrs
                          cases o1 with
                          | none => obtain rfl := Library.ok_inj hrs; exact hB.2.2.1
                          | some _ =>
                            exact placesOwedUpInv_apply6 hB.1 hB.2.1 hB.2.2.1 (by simp [LinkEffect.no_actions_eq])
                              (fun _ _ k hk hg => owedUpNoUnreach_iff.mp hB.2.2.2.1 k hk _ hg)
                              (fun hc => by cases hc) hrs
                      | RouterAdvertisement _ _ _ _ _ _ =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hra, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        unfold discovery.Link.router_advertised at hra
                        rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hra
                        obtain rfl := Library.ok_inj hra; exact hB.2.2.1
                      | Redirect _ _ =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hred, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        unfold discovery.Link.redirected at hred
                        rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hred
                        obtain rfl := Library.ok_inj hred; exact hB.2.2.1
                      | NeighborSolicitation _ =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hsol, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        unfold discovery.Link.solicited at hsol
                        obtain ⟨at', _, hsol⟩ := Library.bind_ok_inv hsol
                        by_cases heq : at' = sB.nd.own_len
                        · rw [ite_eq_left heq] at hsol; obtain rfl := Library.ok_inj hsol; exact hB.2.2.1
                        · rw [ite_eq_right heq] at hsol
                          obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol; obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                          obtain ⟨⟨_, b0⟩, _, hsol⟩ := Library.bind_ok_inv hsol; simp only [Std.uncurry_apply_pair] at hsol
                          cases b0 with
                          | true =>
                            simp only [↓reduceIte] at hsol
                            obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol; obtain ⟨b1, _, hsol⟩ := Library.bind_ok_inv hsol
                            cases b1 with
                            | true => simp only [↓reduceIte] at hsol; exact placesOwedUpInv_found_duplicate hB.1.inv hB.2.2.1 hB.2.2.2.1 hsol
                            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hsol; obtain rfl := Library.ok_inj hsol; exact hB.2.2.1
                          | false =>
                            simp only [Bool.false_eq_true, ↓reduceIte] at hsol
                            obtain ⟨b1, _, hsol⟩ := Library.bind_ok_inv hsol
                            cases b1 with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hsol; obtain rfl := Library.ok_inj hsol; exact hB.2.2.1
                            | true =>
                              simp only [↓reduceIte] at hsol
                              obtain ⟨⟨b2, sC⟩, hadm, hsol⟩ := Library.bind_ok_inv hsol; simp only [Std.uncurry_apply_pair] at hsol
                              have hC : PlacesLinkStateRel p set v sC ∧ sC.medium = .Ethernet ∧
                                  PlacesOwedUpInvWith .backed p v sC ∧
                                  OwedUpNoUnreach placesMem sC ∧ NoDueFailV6 placesMem v.ms sC := by
                                cases (LinkEffect.admit_solicited_effect placesMem sB s1.now b2 sC).mp hadm with
                                | run _ hpr _ =>
                                  cases hpr with
                                  | spare _ => exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2⟩
                                  | pruned _ hprune =>
                                    obtain ⟨hrC, heC, houC, hnuC, hdueC⟩ :=
                                      placesOwedUpInv_prune_owed hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2 hn1 hprune
                                    exact ⟨hrC, heC, houC, hnuC, hdueC⟩
                              cases b2 with
                              | false => simp only [Bool.false_eq_true, ↓reduceIte] at hsol; obtain rfl := Library.ok_inj hsol; exact hC.2.2.1
                              | true =>
                                simp only [↓reduceIte] at hsol
                                obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol; obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                                obtain ⟨sD, happ, hsol⟩ := Library.bind_ok_inv hsol
                                have houD := placesOwedUpInv_apply6 hC.1 hC.2.1 hC.2.2.1
                                  (fun hc => by simp [LinkEffect.no_actions_eq] at hc)
                                  (fun _ _ k hk hg => owedUpNoUnreach_iff.mp hC.2.2.2.1 k hk _ hg)
                                  (fun hc => by cases hc) happ
                                have hnuD := (places_apply6_noUnreach hC.1.inv hC.2.2.2.1 hC.2.2.2.2
                                  (by simp [LinkEffect.no_actions_eq]) happ).1
                                obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol; obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                                obtain ⟨o1, _, hsol⟩ := Library.bind_ok_inv hsol
                                cases o1 with
                                | none => obtain rfl := Library.ok_inj hsol; exact houD
                                | some _ =>
                                  dsimp only at hsol; obtain ⟨_, _, hsol⟩ := Library.bind_ok_inv hsol
                                  split at hsol <;> (
                                    obtain ⟨⟨_, _⟩, howe, hsol⟩ := Library.bind_ok_inv hsol; simp only [Std.uncurry_apply_pair] at hsol
                                    obtain rfl := Library.ok_inj hsol
                                    obtain ⟨e1, e2, e3, _⟩ := places_owe_nd_upClean howe
                                    exact placesOwedUpInv_of_noUnreach_fields houD hnuD e1 e2 e3)
                      | NeighborAdvertisement _ _ _ _ =>
                        rw [hrh] at hd; dsimp only at hd
                        obtain ⟨s3, hadv, hd⟩ := Library.bind_ok_inv hd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
                        exact placesOwedUpInv_advertised hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hadv
            split at hcli <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hdisc)
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hcli; exact hou1
  cases LinkEffect.arrive_to_run placesMem s now below (a, s') hrun with
  | overLimitIp _ hip _ | ip _ hip _ _ => rw [heth] at hip; cases hip
  | overLimitEth _ _ hadv _ | fast4 _ _ hadv _ _ _ =>
    have hcopy : { s with medium := .Ethernet } = s := by cases s; simp only at heth; subst heth; rfl
    rw [hcopy, LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; exact hou
  | @short now1 s1 _ htime _ hadv _ _ _ hshort =>
    have hcopy : { s with medium := .Ethernet } = s := by cases s; simp only at heth; subst heth; rfl
    rw [hcopy] at hadv
    have hs1_eq : s1 = LinkEffect.advancedLink s now1 := Library.ok_inj (hadv.symm.trans (LinkEffect.advance_eq placesMem s now1))
    have hnow1_le : now1.val ≤ v.ms := by
      unfold fictionet_core.layer.call_time at htime
      split at htime
      · obtain rfl := Library.ok_inj htime; omega
      · rename_i hge; have hv := Library.sub_val htime; have hnot : ¬ (now.val < core.num.U64.MAX.val) := hge; omega
    have hle1 : s.now.val ≤ s1.now.val := by
      rw [hs1_eq]; change s.now.val ≤ (LinkEffect.advancedNow s.now now1).val; rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _
    have hn1 : s1.now.val ≤ v.ms := by
      rw [hs1_eq]; change (LinkEffect.advancedNow s.now now1).val ≤ v.ms; rw [LinkEffect.advancedNow_val]; omega
    have hrel1 : PlacesLinkStateRel p set v s1 :=
      places_clock_deferral_preserves h (Effect.Interface.places_advance_inv h.inv hadv)
        (Top.places_advance_extra_inv h.extra hadv)
        (by rw [hs1_eq]; rfl) hle1 (fun _ => hn1)
    have hm1 : s1.medium = .Ethernet := by rw [hs1_eq]; exact heth
    have hou1 : PlacesOwedUpInvWith .backed p v s1 := by rw [hs1_eq]; exact hou
    have hnu1 : OwedUpNoUnreach placesMem s1 := by rw [hs1_eq]; exact hnu
    have hndf1 : NoDueFailV6 placesMem v.ms s1 := by rw [hs1_eq]; exact hndf
    rcases LinkEffect.arrive_short_client_or_drop hshort with heq | ⟨_, _, _, _, hcli⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj heq; exact hou1
    · exact hclient hrel1 hm1 hn1 hou1 hnu1 hndf1 hcli
  | @eth now1 s1 _ htime _ hadv _ hethRun _ _ =>
    have hcopy : { s with medium := .Ethernet } = s := by cases s; simp only at heth; subst heth; rfl
    rw [hcopy] at hadv
    have hs1_eq : s1 = LinkEffect.advancedLink s now1 := Library.ok_inj (hadv.symm.trans (LinkEffect.advance_eq placesMem s now1))
    have hnow1_le : now1.val ≤ v.ms := by
      unfold fictionet_core.layer.call_time at htime
      split at htime
      · obtain rfl := Library.ok_inj htime; omega
      · rename_i hge; have hv := Library.sub_val htime; have hnot : ¬ (now.val < core.num.U64.MAX.val) := hge; omega
    have hle1 : s.now.val ≤ s1.now.val := by
      rw [hs1_eq]; change s.now.val ≤ (LinkEffect.advancedNow s.now now1).val; rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _
    have hn1 : s1.now.val ≤ v.ms := by
      rw [hs1_eq]; change (LinkEffect.advancedNow s.now now1).val ≤ v.ms; rw [LinkEffect.advancedNow_val]; omega
    have hrel1 : PlacesLinkStateRel p set v s1 :=
      places_clock_deferral_preserves h (Effect.Interface.places_advance_inv h.inv hadv)
        (Top.places_advance_extra_inv h.extra hadv)
        (by rw [hs1_eq]; rfl) hle1 (fun _ => hn1)
    have hm1 : s1.medium = .Ethernet := by rw [hs1_eq]; exact heth
    have hou1 : PlacesOwedUpInvWith .backed p v s1 := by rw [hs1_eq]; exact hou
    have hnu1 : OwedUpNoUnreach placesMem s1 := by rw [hs1_eq]; exact hnu
    have hndf1 : NoDueFailV6 placesMem v.ms s1 := by rw [hs1_eq]; exact hndf
    cases hethRun with
    | decodeErr _ | tagged _ _ | otherUnicast _ _ _ _ | llc _ _ _ _ _ _ => exact hou1
    | client _ _ _ _ _ _ _ hcli => exact hclient hrel1 hm1 hn1 hou1 hnu1 hndf1 hcli



/-! ## 2. `Used::set_ip_addrs` and `Port::new` `NoUnreach4` preservation -/

theorem placesOwedUpInv_used_set_ip_addrs_gen {D R : Type} {p : Nat} {v : View R}
    {self after : interface.Used D} {now : U64} {cidrs : Slice IpCidr} {ok_ : Bool}
    (hinv : PlacesLinkInv self.link) (hnu4 : NoUnreach4 self.link)
    (hrun : interface.Used.set_ip_addrs self now cidrs = ok (ok_, after)) :
    NoUnreach4 after.link ∧
    (PlacesOwedUpInv p v self.link → PlacesOwedUpInv p v after.link) := by
  let Q : PLink → Prop := fun l => PlacesOwedUpInv p v self.link → PlacesOwedUpInv p v l
  have hvset : ∀ {l : PLink}, Q l → PlacesOwedUpInv p v self.link → PlacesOwedUpInv p v l :=
    fun h h0 => h h0
  have hnu4_ou : ∀ {l l' : PLink}, NoUnreach4 l → Q l →
      l'.owed_up = l.owed_up → l'.owed_up_start = l.owed_up_start → l'.owed_up_len = l.owed_up_len →
      l'.nd.cache = l.nd.cache → NoUnreach4 l' ∧ Q l' := by
    intro l l' h4 ho e1 e2 e3 e4
    refine ⟨noUnreach4_of_fields h4 e1 e2 e3, fun hbase k hk item hg => ?_⟩
    rw [e1, e2] at hg; rw [e3] at hk
    cases item with
    | Unreachable4 a => exact absurd hg (h4 k hk a)
    | Unreachable a =>
      obtain ⟨hlk, ha0, hmc, hf⟩ := ho hbase k hk (.Unreachable a) hg
      exact ⟨hlk, ha0, hmc, by rw [e4]; exact hf⟩
    | NoSource a =>
      obtain ⟨hor, ha0, hmc⟩ := ho hbase k hk (.NoSource a) hg
      exact ⟨hor.elim Or.inl (fun hr => Or.inr (by rw [e4]; exact hr)), ha0, hmc⟩
    | Address _ | Parameters _ | GivenUp _ => trivial
  have hstep : ∀ l call ans l', (PlacesLinkInv l ∧ NoUnreach4 l ∧ Q l) →
      ((∃ r, call = .Address4 r) ∨ ∃ r, call = .Address r) →
      Link.call placesMem l now call = ok (ans, l') →
      PlacesLinkInv l' ∧ NoUnreach4 l' ∧ Q l' := by
    intro l call ans l' ⟨hi, h4, ho⟩ hkind hc
    refine ⟨Top.places_call_inv now l call ans l' hi hc, ?_⟩
    unfold Link.call at hc
    obtain ⟨s1, hadv, hc⟩ := Library.bind_ok_inv hc
    rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
    have hi1 := Effect.Interface.places_advance_inv hi (LinkEffect.advance_eq placesMem l now)
    rcases hkind with ⟨rq, rfl⟩ | ⟨rq, rfl⟩
    · obtain ⟨s2, ha4, hok⟩ := Library.bind_ok_inv hc; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
      obtain ⟨hfr, _, _⟩ := places_address4_spec hi1.addresses_len_le hi1.owed_start_lt hi1.owed_len_le ha4
      exact hnu4_ou h4 ho (by rw [hfr]; rfl) (by rw [hfr]; rfl) (by rw [hfr]; rfl) (by rw [hfr]; rfl)
    · obtain ⟨s2, hreq, hok⟩ := Library.bind_ok_inv hc; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
      unfold discovery.Link.request at hreq
      cases rq with
      | Withdraw _ =>
        unfold discovery.Link.withdraw at hreq; obtain ⟨s2a, hd, hw⟩ := Library.bind_ok_inv hreq
        have hk1 := LinkEffect.drop_owed_na_keeps_parts placesMem hd
        have h2a := hnu4_ou h4 ho hk1.owed_up hk1.owed_up_start hk1.owed_up_len (congrArg nd.Nd.cache hk1.nd)
        unfold discovery.Link.withdraw_own at hw; obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw
        split at hw
        · obtain rfl := Library.ok_inj hw; exact h2a
        · obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw; obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw
          obtain ⟨⟨_, _⟩, _, hw⟩ := Library.bind_ok_inv hw; simp only [Std.uncurry_apply_pair] at hw
          obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw; obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw
          obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw; obtain rfl := Library.ok_inj hw; exact h2a
      | Install _ _ _ _ =>
        dsimp only at hreq; split at hreq
        · obtain rfl := Library.ok_inj hreq; exact ⟨h4, ho⟩
        · unfold discovery.Link.install at hreq
          obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq; obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
          split at hreq
          · obtain rfl := Library.ok_inj hreq; exact ⟨h4, ho⟩
          · obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq; obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
            obtain ⟨sa, hsa, hreq⟩ := Library.bind_ok_inv hreq
            have ha : (sa.owed_up_start.val < 32 ∧ sa.upward_notices = 16#usize) ∧ NoUnreach4 sa ∧ Q sa := by
              split at hsa
              · obtain rfl := Library.ok_inj hsa; exact ⟨⟨hi1.owed_up_start_lt, hi1.upward_notices_eq⟩, h4, ho⟩
              · have hk := LinkEffect.drop_owed_na_keeps_parts placesMem hsa
                exact ⟨⟨by rw [hk.owed_up_start]; exact hi1.owed_up_start_lt, by rw [hk.upward_notices]; exact hi1.upward_notices_eq⟩,
                  hnu4_ou h4 ho hk.owed_up hk.owed_up_start hk.owed_up_len (congrArg nd.Nd.cache hk.nd)⟩
            obtain ⟨sb, hsb, hreq⟩ := Library.bind_ok_inv hreq
            have hb : (sb.owed_up_start.val < 32 ∧ sb.upward_notices = 16#usize) ∧ NoUnreach4 sb ∧ Q sb := by
              unfold discovery.Link.withdraw_own at hsb; obtain ⟨_, _, hsb⟩ := Library.bind_ok_inv hsb
              split at hsb
              · obtain rfl := Library.ok_inj hsb; exact ha
              · obtain ⟨_, _, hsb⟩ := Library.bind_ok_inv hsb; obtain ⟨_, _, hsb⟩ := Library.bind_ok_inv hsb
                obtain ⟨⟨_, _⟩, _, hsb⟩ := Library.bind_ok_inv hsb; simp only [Std.uncurry_apply_pair] at hsb
                obtain ⟨_, _, hsb⟩ := Library.bind_ok_inv hsb; obtain ⟨_, _, hsb⟩ := Library.bind_ok_inv hsb
                obtain ⟨_, _, hsb⟩ := Library.bind_ok_inv hsb; obtain rfl := Library.ok_inj hsb; exact ha
            obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
            split at hreq
            · obtain rfl := Library.ok_inj hreq; exact hb.2
            · obtain ⟨⟨_, _⟩, _, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
              obtain ⟨⟨_, _⟩, _, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
              obtain ⟨sc, hsc, hreq⟩ := Library.bind_ok_inv hreq
              have hc' : (sc.owed_up_start.val < 32 ∧ sc.upward_notices = 16#usize) ∧ NoUnreach4 sc ∧ Q sc := by
                split at hsc
                · obtain ⟨_, _, hsc⟩ := Library.bind_ok_inv hsc; obtain ⟨⟨_, n⟩, hdraw, hsc⟩ := Library.bind_ok_inv hsc; simp only [Std.uncurry_apply_pair] at hsc
                  obtain ⟨_, _, hsc⟩ := Library.bind_ok_inv hsc; obtain ⟨_, _, hsc⟩ := Library.bind_ok_inv hsc
                  obtain ⟨_, _, hsc⟩ := Library.bind_ok_inv hsc
                  have hk := LinkEffect.schedule_keeps_parts placesMem hsc
                  have hnc : n.cache = sb.nd.cache := by
                    unfold nd.Nd.draw at hdraw; obtain ⟨⟨_, _⟩, _, hdraw⟩ := Library.bind_ok_inv hdraw
                    simp only [Std.uncurry_apply_pair] at hdraw; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdraw; rfl
                  exact ⟨⟨by rw [hk.owed_up_start]; exact hb.1.1, by rw [hk.upward_notices]; exact hb.1.2⟩,
                    hnu4_ou hb.2.1 hb.2.2 hk.owed_up hk.owed_up_start hk.owed_up_len (by rw [hk.nd, hnc])⟩
                · obtain rfl := Library.ok_inj hsc; exact hb
              obtain ⟨⟨_, sd⟩, hsd, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
              have hd : (sd.owed_up_start.val < 32 ∧ sd.upward_notices = 16#usize) ∧ NoUnreach4 sd ∧ Q sd := by
                unfold discovery.Link.new_own at hsd
                obtain ⟨⟨_, _⟩, _, hsd⟩ := Library.bind_ok_inv hsd; simp only [Std.uncurry_apply_pair] at hsd
                obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
                split at hsd
                · obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd; obtain ⟨⟨_, n⟩, hdn, hsd⟩ := Library.bind_ok_inv hsd; simp only [Std.uncurry_apply_pair] at hsd
                  obtain ⟨_, hsch, hsd⟩ := Library.bind_ok_inv hsd; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hsd
                  have hk := LinkEffect.schedule_keeps_parts placesMem hsch
                  have hnc : n.cache = sc.nd.cache := by
                    unfold nd.Nd.draw_nonce at hdn; obtain ⟨⟨_, _⟩, _, hdn⟩ := Library.bind_ok_inv hdn
                    simp only [Std.uncurry_apply_pair] at hdn; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdn; rfl
                  exact ⟨⟨by rw [hk.owed_up_start]; exact hc'.1.1, by rw [hk.upward_notices]; exact hc'.1.2⟩,
                    hnu4_ou hc'.2.1 hc'.2.2 hk.owed_up hk.owed_up_start hk.owed_up_len (by rw [hk.nd, hnc])⟩
                · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hsd; exact hc'
              obtain ⟨⟨_, _⟩, _, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
              obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq; obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
              obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq; obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
              split at hreq
              · obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
                obtain ⟨⟨_, _⟩, howe, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
                obtain rfl := Library.ok_inj hreq
                cases (LinkEffect.owe_up_effect placesMem _ _ _ _).mp howe with
                | full _ => exact hd.2
                | @queued cap place len ring ring' back hroom hcap hnext hread hwrite hcnt =>
                  have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq _))
                  subst hcap32
                  have hlt32 : sd.owed_up_len.val < 32 := by have h16 := hd.1.2; change sd.owed_up_len < sd.upward_notices at hroom; rw [h16] at hroom; scalar_tac
                  obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec sd.owed_up_start sd.owed_up_len 32#usize hd.1.1 hlt32
                  have hpm : place.val = (sd.owed_up_start.val + sd.owed_up_len.val) % 32 := by rw [Library.ok_inj (hnext.symm.trans hp0), hp0v]; rfl
                  have hplt : place.val < 32 := by omega
                  have hring_val := places_array_update_val sd.owed_up hplt hread hwrite
                  have hslot : ∀ k < len.val, ∀ x, (back ring').val[(sd.owed_up_start.val + k) % 32]? = some x →
                      (k < sd.owed_up_len.val ∧ sd.owed_up.val[(sd.owed_up_start.val + k) % 32]? = some x) ∨
                      ∃ ev, x = .Address ev := by
                    intro k hk x hg; rw [hring_val] at hg
                    by_cases hke : k = sd.owed_up_len.val
                    · subst hke; rw [← hpm, List.getElem?_set_self (by rw [sd.owed_up.property]; exact hplt)] at hg
                      exact Or.inr ⟨_, (Option.some.inj hg).symm⟩
                    · have hne : (sd.owed_up_start.val + k) % 32 ≠ place.val := by rw [hpm]; have hlenv : len.val = sd.owed_up_len.val + 1 := hcnt; omega
                      rw [List.getElem?_set_ne hne.symm] at hg; exact Or.inl ⟨by have hlenv : len.val = sd.owed_up_len.val + 1 := hcnt; omega, hg⟩
                  refine ⟨fun k hk a hg => ?_, fun hbase k hk item hg => ?_⟩
                  · rcases hslot k hk (.Unreachable4 a) hg with ⟨hk0, hg0⟩ | ⟨_, hc0⟩
                    · exact hd.2.1 k hk0 a hg0
                    · cases hc0
                  · rcases hslot k hk item hg with ⟨hk0, hg0⟩ | ⟨_, rfl⟩
                    · exact hd.2.2 hbase k hk0 item hg0
                    · trivial
              · obtain rfl := Library.ok_inj hreq; exact hd.2
  have hrep_pres : ∀ {u1 u2 : interface.Used D} {own : fictionet_layer_ip.given.GivenAddrs},
      (PlacesLinkInv u1.link ∧ NoUnreach4 u1.link ∧ Q u1.link) →
      interface.Used.replace u1 now own = ok u2 →
      PlacesLinkInv u2.link ∧ NoUnreach4 u2.link ∧ Q u2.link := by
    intro u1 u2 own h0 hrep
    have hwd : ∀ {x y : interface.Used D} {a : fictionet_core.addresses.Address},
        (PlacesLinkInv x.link ∧ NoUnreach4 x.link ∧ Q x.link) →
        interface.Used.withdraw x now a = ok y → PlacesLinkInv y.link ∧ NoUnreach4 y.link ∧ Q y.link := by
      intro x y a hp hw; unfold interface.Used.withdraw at hw
      obtain ⟨c, hc0, h1⟩ := Library.bind_ok_inv hw; obtain ⟨⟨_, _⟩, hc, h2⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h2; obtain rfl := Library.ok_inj h2
      cases a with
      | V4 _ => simp only [lift, Std.bind_ok] at hc0; obtain rfl := Library.ok_inj hc0; exact hstep _ _ _ _ hp (Or.inl ⟨_, rfl⟩) hc
      | V6 _ => simp only [lift, Std.bind_ok] at hc0; obtain rfl := Library.ok_inj hc0; exact hstep _ _ _ _ hp (Or.inr ⟨_, rfl⟩) hc
    have hins : ∀ {x y : interface.Used D} {a : fictionet_core.addresses.Address} {any : Bool},
        (PlacesLinkInv x.link ∧ NoUnreach4 x.link ∧ Q x.link) →
        interface.Used.install x now a any = ok y → PlacesLinkInv y.link ∧ NoUnreach4 y.link ∧ Q y.link := by
      intro x y a any hp hi; unfold interface.Used.install at hi
      obtain ⟨c, hc0, h1⟩ := Library.bind_ok_inv hi; obtain ⟨⟨_, _⟩, hc, h2⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h2; obtain rfl := Library.ok_inj h2
      cases a with
      | V4 _ => simp only [lift, Std.bind_ok] at hc0; obtain rfl := Library.ok_inj hc0; exact hstep _ _ _ _ hp (Or.inl ⟨_, rfl⟩) hc
      | V6 _ => simp only [lift, Std.bind_ok] at hc0; obtain rfl := Library.ok_inj hc0; exact hstep _ _ _ _ hp (Or.inr ⟨_, rfl⟩) hc
    have hl0 : ∀ (old new : Slice IpCidr) (k : Nat) (x y : interface.Used D) (at_ : Usize),
        Usize.max - at_.val = k → (PlacesLinkInv x.link ∧ NoUnreach4 x.link ∧ Q x.link) →
        interface.Used.replace_loop0 x now old new at_ = ok y →
        PlacesLinkInv y.link ∧ NoUnreach4 y.link ∧ Q y.link := by
      intro old new k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x y at_ hk hp hr; subst hk; rw [interface.Used.replace_loop0.eq_def] at hr; dsimp only at hr
        by_cases hlt : at_ < Slice.len old
        · rw [ite_eq_left hlt] at hr; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨s1, hs1, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨s2, hs2, h6⟩ := Library.bind_ok_inv h5
          obtain ⟨at1, hat1, _⟩ := Loop.loopIndex_next at_ (Slice.len old) hlt; rw [hat1, bind_ok] at h6
          have hp1 : PlacesLinkInv s1.link ∧ NoUnreach4 s1.link ∧ Q s1.link := by
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs1; exact hwd hp hs1
            | true => simp only [↓reduceIte] at hs1; obtain rfl := Library.ok_inj hs1; exact hp
          have hp2 : PlacesLinkInv s2.link ∧ NoUnreach4 s2.link ∧ Q s2.link := by
            cases o with
            | none => obtain rfl := Library.ok_inj hs2; exact hp1
            | some _ =>
              dsimp only at hs2; obtain ⟨b1, _, h7⟩ := Library.bind_ok_inv hs2
              cases b1 with
              | true => simp only [↓reduceIte] at h7; obtain rfl := Library.ok_inj h7; exact hp1
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h7; obtain ⟨b2, _, h8⟩ := Library.bind_ok_inv h7
                cases b2 with
                | false => simp only [Bool.false_eq_true, ↓reduceIte] at h8; exact hwd hp1 h8
                | true => simp only [↓reduceIte] at h8; obtain rfl := Library.ok_inj h8; exact hp1
          exact ih (Usize.max - at1.val) (by scalar_tac) s2 y at1 rfl hp2 h6
        · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact hp
    have hl1 : ∀ (old new : Slice IpCidr) (k : Nat) (x y : interface.Used D) (at_ : Usize),
        Usize.max - at_.val = k → (PlacesLinkInv x.link ∧ NoUnreach4 x.link ∧ Q x.link) →
        interface.Used.replace_loop1 x now old new at_ = ok y →
        PlacesLinkInv y.link ∧ NoUnreach4 y.link ∧ Q y.link := by
      intro old new k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x y at_ hk hp hr; subst hk; rw [interface.Used.replace_loop1.eq_def] at hr; dsimp only at hr
        by_cases hlt : at_ < Slice.len new
        · rw [ite_eq_left hlt] at hr; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨b1, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨s1, hs1, h6⟩ := Library.bind_ok_inv h5
          obtain ⟨o, _, h7⟩ := Library.bind_ok_inv h6; obtain ⟨s2, hs2, h8⟩ := Library.bind_ok_inv h7
          obtain ⟨at1, hat1, _⟩ := Loop.loopIndex_next at_ (Slice.len new) hlt; rw [hat1, bind_ok] at h8
          have hp1 : PlacesLinkInv s1.link ∧ NoUnreach4 s1.link ∧ Q s1.link := by
            cases hc : ((¬ b) && (¬ b1)) with
            | false => rw [hc] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1; obtain rfl := Library.ok_inj hs1; exact hp
            | true => rw [hc] at hs1; simp only [↓reduceIte] at hs1; exact hins hp hs1
          have hp2 : PlacesLinkInv s2.link ∧ NoUnreach4 s2.link ∧ Q s2.link := by
            cases o with
            | none => obtain rfl := Library.ok_inj hs2; exact hp1
            | some _ =>
              dsimp only at hs2; obtain ⟨b2, _, h9⟩ := Library.bind_ok_inv hs2
              cases b2 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h9; exact hins hp1 h9
              | true => simp only [↓reduceIte] at h9; obtain rfl := Library.ok_inj h9; exact hp1
          exact ih (Usize.max - at1.val) (by scalar_tac) s2 y at1 rfl hp2 h8
        · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact hp
    unfold interface.Used.replace at hrep
    obtain ⟨old, _, h1⟩ := Library.bind_ok_inv hrep; obtain ⟨new, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨ua, hr0, h3⟩ := Library.bind_ok_inv h2; obtain ⟨ub, hr1, h4⟩ := Library.bind_ok_inv h3
    obtain rfl := Library.ok_inj h4
    exact hl1 old new _ ua ub 0#usize rfl (hl0 old new _ u1 ua 0#usize rfl h0 hr0) hr1
  unfold interface.Used.set_ip_addrs at hrun
  obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
  cases o with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun; exact ⟨hnu4, hvset id⟩
  | some _ =>
    dsimp only at hrun; obtain ⟨⟨_, _, _, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun; exact ⟨hnu4, hvset id⟩
    · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨b1, _, hrun⟩ := Library.bind_ok_inv hrun
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun; exact ⟨hnu4, hvset id⟩
      | true =>
        simp only [↓reduceIte] at hrun; obtain ⟨ua, hrep, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, h4a, hoa⟩ := hrep_pres ⟨hinv, hnu4, id⟩ hrep
        obtain ⟨ub, hab, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
        unfold interface.Used.answer_broadcasts at hab
        obtain ⟨_, _, hab⟩ := Library.bind_ok_inv hab; obtain ⟨_, _, hab⟩ := Library.bind_ok_inv hab
        obtain ⟨l', hsetb, hab⟩ := Library.bind_ok_inv hab; obtain rfl := Library.ok_inj hab
        obtain ⟨w, hw⟩ := LinkEffect.set_ipv4_broadcasts_to_run placesMem ua.link _ l' hsetb
        have hloop_b : ∀ {cur fin : PLink} {at_ : Usize},
            LinkEffect.SetIpv4BroadcastsLoopRun placesMem cur at_ fin →
            fin.owed_up = cur.owed_up ∧ fin.owed_up_start = cur.owed_up_start ∧
            fin.owed_up_len = cur.owed_up_len ∧ fin.nd.cache = cur.nd.cache := by
          intro cur fin at_ hr; induction hr with
          | done _ => exact ⟨rfl, rfl, rfl, rfl⟩
          | clear _ hf _ _ _ hfh _ _ _ _ ih =>
            have hff : ∀ {a b : PLink} {i : Usize}, LinkEffect.FailureForgotten placesMem a i b →
                b.owed_up = a.owed_up ∧ b.owed_up_start = a.owed_up_start ∧ b.owed_up_len = a.owed_up_len ∧ b.nd.cache = a.nd.cache := by
              intro a b i h; cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩
            have h1 := hff hf; rw [LinkEffect.forget_neighbour_hint_eq] at hfh; obtain rfl := Library.ok_inj hfh
            exact ⟨ih.1.trans h1.1, ih.2.1.trans h1.2.1, ih.2.2.1.trans h1.2.2.1, ih.2.2.2.trans h1.2.2.2⟩
          | keep _ hf _ _ _ _ _ ih =>
            have hff : ∀ {a b : PLink} {i : Usize}, LinkEffect.FailureForgotten placesMem a i b →
                b.owed_up = a.owed_up ∧ b.owed_up_start = a.owed_up_start ∧ b.owed_up_len = a.owed_up_len ∧ b.nd.cache = a.nd.cache := by
              intro a b i h; cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩
            have h1 := hff hf
            exact ⟨ih.1.trans h1.1, ih.2.1.trans h1.2.1, ih.2.2.1.trans h1.2.2.1, ih.2.2.2.trans h1.2.2.2⟩
        have hlb := hloop_b hw.loopRun
        have htr_fr : ∀ {a b : PLink}, LinkEffect.TrimNeighboursRun placesMem a b →
            b.owed_up = a.owed_up ∧ b.owed_up_start = a.owed_up_start ∧
            b.owed_up_len = a.owed_up_len ∧ b.nd.cache = a.nd.cache := by
          intro a b hr; cases hr; exact ⟨rfl, rfl, rfl, rfl⟩
        have htf := htr_fr ((LinkEffect.trim_neighbours_effect placesMem _ _).mp hw.trimCall)
        have hfin : NoUnreach4 l' ∧ Q l' := hnu4_ou h4a hoa
          (by rw [hw.outEq]; exact htf.1.trans hlb.1)
          (by rw [hw.outEq]; exact htf.2.1.trans hlb.2.1)
          (by rw [hw.outEq]; exact htf.2.2.1.trans hlb.2.2.1)
          (by rw [hw.outEq]; exact htf.2.2.2.trans hlb.2.2.2)
        exact ⟨hfin.1, hvset hfin.2⟩

theorem placesOwedUpInv_used_set_ip_addrs {D R : Type} {p : Nat} {v : View R}
    {self after : interface.Used D} {now : U64} {cidrs : Slice IpCidr} {ok_ : Bool}
    (hinv : PlacesLinkInv self.link) (hnu4 : NoUnreach4 self.link)
    (hou : PlacesOwedUpInv p v self.link)
    (hrun : interface.Used.set_ip_addrs self now cidrs = ok (ok_, after)) :
    NoUnreach4 after.link ∧ PlacesOwedUpInv p v after.link :=
  let ⟨h4, hq⟩ := placesOwedUpInv_used_set_ip_addrs_gen (p := p) (v := v) hinv hnu4 hrun
  ⟨h4, hq hou⟩

theorem placesOwedUpInv_port_new {D R : Type} {driver : fictionet_stack.device.Device D}
    {device : D} {hw : fictionet_net.address.HardwareAddress} {secrets : interface.LinkSecrets}
    {addrs : Slice IpCidr} {port : interface.Port D} {used : interface.Used D}
    {p : Nat} {v : View R}
    (hnew : interface.Port.new driver device hw secrets addrs = ok (.Ok port))
    (hu : port.used = some used) :
    NoUnreach4 used.link ∧ PlacesOwedUpInv p v used.link := by
  obtain ⟨_, med, station, _, mtu, arenas, _, u1, _, _, _, _, _, _, hl, hset, rfl⟩ :=
    Effect.Interface.port_new_ok_inv hnew
  obtain rfl := Option.some.inj hu
  obtain ⟨hi, _, _, _, _, _, _, _, howup⟩ := places_link_new_bridge arenas med station _ mtu hl
  have hnu := owedUpNoUnreach_of_len_zero howup
  exact placesOwedUpInv_used_set_ip_addrs hi (noUnreach4_of_noUnreach hnu) (placesOwedUpInv_of_len_zero howup) hset

end RouterProofs.Contained.Link
