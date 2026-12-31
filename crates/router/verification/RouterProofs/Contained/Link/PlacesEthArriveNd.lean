import RouterProofs.Contained.Link.PlacesEthArriveArp
import RouterProofs.Top.GluePlacesDisc
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.ReplyLink
import LinkLayer.Effect.Discovery.RouterAdvertised

/-! # Ethernet Neighbor Discovery arrival containment on `Places`

Proves `PlacesLinkStateRel` preservation across `discovery::Link::solicited`,
`discovery::Link::advertised`, and `discovery::Link::discovery` on router
`Places` links. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `solicited`, `advertised`, and `discovery` preservation -/

private theorem places_solicited_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {f : Octets} {before icmp : Octets} {env : ndwire.Envelope}
    {target : U128} {rd : ndwire.Read} {optNonce : Option Octets} {hasSlla : Bool} {flags : Nat}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hnow : s.now.val = v.ms)
    (hpre : EthConflictsPrefix p v f)
    (hlist : v.listens6 p (core.num.U128.to_be_bytes env.destination).val = true)
    (hheard : (p, f) ∈ v.heard)
    (hcar6 : Carries6 f before icmp)
    (hsrc : part before 8 16 = (core.num.U128.to_be_bytes env.source).val)
    (hsrc_ne1 : env.source ≠ 1#u128)
    (hsrc_nmc : (core.num.U128.to_be_bytes env.source).val.getD 0 0#u8 ≠ 255#u8)
    (hb0 : byte icmp 0 = 135)
    (hpt : part icmp 8 16 = (core.num.U128.to_be_bytes target).val)
    (hslla : ∀ mac, rd.slla = some mac → ∃ opts rest, icmp.drop 8 = opts ++ [1#u8, 1#u8] ++ mac.val ++ rest)
    (hndm : ndMessage f = some (135, flags, (core.num.U128.to_be_bytes env.source).val,
      (core.num.U128.to_be_bytes env.destination).val, (core.num.U128.to_be_bytes target).val, optNonce, hasSlla))
    (hzero_ns : env.source = 0#u128 → hasSlla = false ∧
      part (core.num.U128.to_be_bytes env.destination).val 0 13 =
        [0xff#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 0xff#u8])
    (hnonce_ns : ∀ n, optNonce = some n → rd.nonce ≠ 0#u64 ∧ rd.nonce.val < 2 ^ 48 ∧ n = Wire.beBytes 6 rd.nonce.val)
    (hnonce_rev : rd.nonce ≠ 0#u64 → optNonce = some (Wire.beBytes 6 rd.nonce.val))
    (hfresh_dl : ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o →
      o.state = .Tentative → o.dad.sent ≠ 0#u32 → s.now.val < o.deadline.val)
    (hrun : discovery.Link.solicited Effect.Places.placesMem s s.now env target rd = ok s') :
    PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)], failed := v.failed ++ readFailed v p set f } s' ∧
      s'.medium = .Ethernet ∧ s'.now = s.now := by
  let vF : View R := { v with failed := v.failed ++ readFailed v p set f }
  have hvF_owed : { v with owed := v.owed ++ [(p, f)], failed := v.failed ++ readFailed v p set f } =
      { vF with owed := vF.owed ++ [(p, f)] } := rfl
  rw [hvF_owed]
  have htarget_ne_bytes : ∀ a : U128, a ≠ target →
      (core.num.U128.to_be_bytes target).val ≠ (core.num.U128.to_be_bytes a).val := fun a hne heq =>
    hne (by
      have := congrArg core.num.U128.from_be_bytes ((Std.Array.eq_iff _ _).mpr heq.symm)
      simpa [AddressOctets.u128_from_to] using this)
  unfold discovery.Link.solicited at hrun
  obtain ⟨at_, hplace, hrun⟩ := Library.bind_ok_inv hrun
  by_cases habs : at_ = s.nd.own_len
  · rw [ite_eq_left habs] at hrun; obtain rfl := Library.ok_inj hrun
    have hF : PlacesLinkStateRel p set vF s :=
      placesLinkStateRel_readFailed_append_of_tentative h heth fun j hj o hget _ => by
        obtain ⟨owned, howned, _⟩ := Top.places_nd_owned_ok s.nd h.inv.own_len_le
        obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec h.inv.own_len_le howned
        obtain ⟨idx, hpost⟩ := LinkLayerNdCore.own_place_in_loop_spec owned target owned.length 0#usize (by scalar_tac) (by scalar_tac)
        have hop : nd.Nd.own_place Effect.Places.placesMem s.nd target = ok idx := by
          unfold nd.Nd.own_place nd.own_place_in; rw [howned, Std.bind_ok]; exact hpost.run
        obtain rfl := Library.ok_inj (hplace.symm.trans hop)
        have hne_addr : o.address ≠ target := fun heq => by
          have hnb := hpost.none_between j (Nat.zero_le _) (by rw [habs]; simp [Slice.length] at holen; omega)
          rw [hoget j hj, hget, Option.map_some, heq] at hnb
          exact hnb rfl
        exact conflicts_false_of_ndMessage_target_ne hndm (htarget_ne_bytes o.address hne_addr)
    exact ⟨placesLinkStateRel_owed_append f hF, heth, rfl⟩
  · rw [ite_eq_right habs] at hrun
    obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨own, hown, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, hown_get⟩ := places_slice_get_eq s.nd.own hown
    have hat_lt : at_.val < s.nd.own_len.val := by
      obtain ⟨at0, hpl0, hat0le⟩ := Top.places_own_place_ok s.nd target h.inv.own_len_le
      obtain rfl := Library.ok_inj (hplace.symm.trans hpl0)
      have : at_.val ≠ s.nd.own_len.val := fun hc => habs (UScalar.eq_of_val_eq hc)
      omega
    obtain ⟨o0, ho0_get, ho0_addr⟩ := places_own_place_found h.inv.own_len_le hat_lt hplace
    rw [hown_get] at ho0_get; obtain rfl := Option.some.inj ho0_get
    have hother_false : ∀ j < s.nd.own_len.val, j ≠ at_.val → ∀ o, s.nd.own.val[j]? = some o →
        v.conflicts p f (core.num.U128.to_be_bytes o.address).val = false := fun j hj hne o hg =>
      conflicts_false_of_ndMessage_target_ne hndm (htarget_ne_bytes o.address
        (ho0_addr ▸ (h.own_inv heth).own_nodup j at_.val hj hat_lt hne o own hg hown_get))
    obtain ⟨⟨os, b⟩, hos, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    cases hst : own.state with
    | Duplicate =>
      rw [hst] at hos; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hos
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hrun
      obtain rfl := Library.ok_inj hrun
      have hF : PlacesLinkStateRel p set vF s :=
        placesLinkStateRel_readFailed_append_of_tentative h heth fun j hj o hg hto =>
          hother_false j hj (fun heq => by subst heq; rw [hown_get] at hg; obtain rfl := Option.some.inj hg; rw [hst] at hto; cases hto) o hg
      exact ⟨placesLinkStateRel_owed_append f hF, heth, rfl⟩
    | Tentative =>
      rw [hst] at hos; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hos
      simp only [↓reduceIte] at hrun
      obtain ⟨ver, hver, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨b1, hb1, hrun_dup⟩ := Library.bind_ok_inv hrun
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun_dup; obtain rfl := Library.ok_inj hrun_dup
        have hign : env.source ≠ 0#u128 ∨ (own.dad.sent ≠ 0#u32 ∧ rd.nonce ≠ 0#u64 ∧ rd.nonce = own.nonce) := by
          have hver_ne : ver ≠ .Duplicate := fun heq => by subst heq; cases Library.ok_inj hb1
          unfold nd.dad_on_ns at hver
          by_cases hsrc0 : env.source = 0#u128
          · simp only [hsrc0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hver
            split at hver
            · rename_i hcond
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
              exact Or.inr ⟨hcond.1.1, hcond.1.2, hcond.2⟩
            · exact absurd (Library.ok_inj hver).symm hver_ne
          · exact Or.inl hsrc0
        have hF : PlacesLinkStateRel p set vF s :=
          placesLinkStateRel_readFailed_append_of_tentative h heth fun j hj o hg _ => by
            by_cases hja : j = at_.val
            · subst hja; rw [hown_get] at hg; obtain rfl := Option.some.inj hg
              have hval_o := (h.own_inv heth).v6_valid at_.val hat_lt own hown_get
              rw [conflicts_eq_of_prefix hpre hndm (core.num.U128.to_be_bytes own.address).property
                (fun hm => hval_o.2.2 (UScalar.eq_of_val_eq hm))]
              rcases hign with hne0 | ⟨hsent_nz, hrn_nz, hrn_eq⟩
              · have hne_b : (core.num.U128.to_be_bytes env.source).val ≠ Wire.beBytes 16 0 := fun heq =>
                  hne0 (by
                    have := (Std.Array.eq_iff _ _).mpr (heq.trans (CodecMeaning.u128_to_be_bytes 0#u128).symm)
                    simpa [AddressOctets.u128_from_to] using congrArg core.num.U128.from_be_bytes this)
                simp [hne_b]
              · have hopt_n : optNonce = some (Wire.beBytes 6 own.nonce.val) := hrn_eq ▸ hnonce_rev hrn_nz
                have hmem_t := (h.untested_inv heth).tentative_tested at_.val hat_lt own hown_get hst hsent_nz
                have hon_nz : own.nonce ≠ 0#u64 := hrn_eq ▸ hrn_nz
                have hno_eq : nonceOpt own.nonce = some (Wire.beBytes 6 own.nonce.val) := by simp [nonceOpt, hon_nz]
                rw [hno_eq] at hmem_t
                have hany_t : (v.tested.any fun t => t.1 == p && t.2.1 == (core.num.U128.to_be_bytes own.address).val &&
                    t.2.2.2 == some (Wire.beBytes 6 own.nonce.val)) = true :=
                  List.any_eq_true.mpr ⟨_, hmem_t, by simp⟩
                rw [hopt_n]; simp [hany_t]
            · exact hother_false j hj hja o hg
        exact ⟨placesLinkStateRel_owed_append f hF, heth, rfl⟩
      | true =>
        simp only [↓reduceIte] at hrun_dup
        have hver_dup : ver = .Duplicate := by
          cases ver <;> simp only [ok.injEq] at hb1 <;> first | rfl | cases hb1
        subst hver_dup
        have hdad_dup : env.source = 0#u128 ∧
            ¬ ((own.dad.sent ≠ 0#u32 ∧ rd.nonce ≠ 0#u64) ∧ rd.nonce = own.nonce) := by
          unfold nd.dad_on_ns at hver
          by_cases hsrc0 : env.source = 0#u128
          · simp only [hsrc0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hver
            refine ⟨hsrc0, fun hmatch => ?_⟩
            have hcond : (((own.dad.sent != 0#u32) && (rd.nonce != 0#u64)) && decide (rd.nonce = own.nonce)) = true := by
              rw [bne_iff_ne.mpr hmatch.1.1, bne_iff_ne.mpr hmatch.1.2, decide_eq_true hmatch.2]; rfl
            rw [ite_eq_left hcond] at hver; cases Library.ok_inj hver
          · have hne : (env.source != 0#u128) = true := bne_iff_ne.mpr hsrc0
            rw [ite_eq_left hne] at hver; cases Library.ok_inj hver
        obtain ⟨hslla_f, hsol_dst⟩ := hzero_ns hdad_dup.1
        have hval_o := (h.own_inv heth).v6_valid at_.val hat_lt own hown_get
        have hconf : v.conflicts p f (core.num.U128.to_be_bytes own.address).val = true := by
          rw [conflicts_eq_of_prefix hpre hndm (core.num.U128.to_be_bytes own.address).property
            (fun hm => hval_o.2.2 (UScalar.eq_of_val_eq hm))]
          have hsrc_ne1_b : (core.num.U128.to_be_bytes env.source).val ≠ Wire.beBytes 16 1 := fun heq =>
            hsrc_ne1 (by
              have := (Std.Array.eq_iff _ _).mpr (heq.trans (CodecMeaning.u128_to_be_bytes 1#u128).symm)
              simpa [AddressOctets.u128_from_to] using congrArg core.num.U128.from_be_bytes this)
          have hsrc_nmc_b : byte (core.num.U128.to_be_bytes env.source).val 0 ≠ 0xff := fun hm =>
            hsrc_nmc (UScalar.eq_of_val_eq hm)
          have hno_echo : (optNonce.elim false fun n =>
              v.tested.any fun t => t.1 == p && t.2.1 == (core.num.U128.to_be_bytes own.address).val && t.2.2.2 == some n) = false := by
            rcases Option.eq_none_or_eq_some optNonce with ho_opt | ⟨n, ho_opt⟩
            · rw [ho_opt]; rfl
            · rw [ho_opt]; dsimp only [Option.elim]; rw [List.any_eq_false]
              intro t ht; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
              intro ⟨htp, hta⟩ htn
              obtain ⟨hnz_r, hlt_r, hn_eq⟩ := hnonce_ns n ho_opt
              obtain ⟨hnz_sent, hopt_eq, _⟩ := (h.untested_inv heth).tested_nonce_eq at_.val hat_lt own hown_get hst
                t.2.2.1 t.2.2.2 (by rcases t with ⟨t1, t2, t3, t4⟩; dsimp only at htp hta ⊢; rw [htp, hta] at ht; exact ht)
              rw [htn] at hopt_eq
              unfold nonceOpt at hopt_eq
              by_cases ho_z : own.nonce = 0#u64
              · rw [ite_eq_left ho_z] at hopt_eq; cases hopt_eq
              · rw [ite_eq_right ho_z] at hopt_eq
                have hbe_eq : Wire.beBytes 6 rd.nonce.val = Wire.beBytes 6 own.nonce.val :=
                  hn_eq.symm.trans (Option.some.inj hopt_eq)
                have hval_eq : rd.nonce.val = own.nonce.val := by
                  have h1 := congrArg Wire.beNat hbe_eq
                  rw [Wire.beNat_beBytes 6 rd.nonce.val, Wire.beNat_beBytes 6 own.nonce.val] at h1
                  have hlt_o := (h.untested_inv heth).tentative_nonce_lt at_.val hat_lt own hown_get hst
                  omega
                exact hdad_dup.2 ⟨⟨hnz_sent, hnz_r⟩, UScalar.eq_of_val_eq hval_eq⟩
          rw [ho0_addr] at hno_echo
          rw [ho0_addr, beq_self_eq_true, bne_iff_ne.mpr hsrc_ne1_b, bne_iff_ne.mpr hsrc_nmc_b, hlist,
            hdad_dup.1, hslla_f, hsol_dst, hno_echo,
            show (core.num.U128.to_be_bytes 0#u128).val = Wire.beBytes 16 0 from CodecMeaning.u128_to_be_bytes 0#u128]
          simp only [beq_self_eq_true, Bool.not_false, Bool.and_true, Bool.true_or]
        have hfail_mem : (p, (core.num.U128.to_be_bytes own.address).val) ∈ v.failed ++ readFailed v p set f :=
          mem_failed_append_readFailed h heth hnow hat_lt hown_get hst (hfresh_dl at_.val hat_lt own hown_get hst) hconf
        have hextra_other : ∀ j < s.nd.own_len.val, j ≠ at_.val → ∀ o, s.nd.own.val[j]? = some o →
            o.state ≠ .Duplicate → (p, (core.num.U128.to_be_bytes o.address).val) ∉ readFailed v p set f := fun j hj hne o hg hnd => by
          cases hsto : o.state with
          | Duplicate => exact absurd hsto hnd
          | Assigned => exact assigned_not_mem_readFailed h heth hj hg hsto
          | Tentative =>
            intro hm; unfold readFailed at hm
            cases hmd : set.device.medium with
            | Ip => rw [hmd] at hm; cases hm
            | Ethernet =>
              rw [hmd] at hm
              obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
              have ha_eq : a = (core.num.U128.to_be_bytes o.address).val := (Prod.mk.inj heq).2
              subst ha_eq
              have hc := (List.mem_filter.mp ha).2
              rw [hother_false j hj hne o hg, Bool.and_false] at hc; cases hc
        obtain ⟨hs', hs'_eth, hs'_now⟩ := places_found_duplicate_eth_preserves (readFailed v p set f) h heth hat_lt
          (fun o hg => by rw [hown_get] at hg; obtain rfl := Option.some.inj hg; exact hst)
          readFailed_mem_own hextra_other
          (fun o hg => by rw [hown_get] at hg; obtain rfl := Option.some.inj hg; exact hfail_mem) hrun_dup
        exact ⟨placesLinkStateRel_owed_append f hs', hs'_eth, hs'_now⟩
    | Assigned =>
      have hF : PlacesLinkStateRel p set vF s :=
        placesLinkStateRel_readFailed_append_of_tentative h heth fun j hj o hg hto =>
          hother_false j hj (fun heq => by subst heq; rw [hown_get] at hg; obtain rfl := Option.some.inj hg; rw [hst] at hto; cases hto) o hg
      rw [hst] at hos; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hos
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hrun
      obtain ⟨⟨b2, s1⟩, hadm, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      have hs1 : PlacesLinkStateRel p set vF s1 ∧ s1.medium = .Ethernet ∧ s1.now = s.now := by
        cases (LinkEffect.admit_solicited_effect Effect.Places.placesMem s s.now b2 s1).mp hadm with
        | run _ hpr _ =>
          cases hpr with
          | spare _ => exact ⟨hF, heth, rfl⟩
          | pruned _ hprune => exact places_prune_owed_eth_preserves hF heth hprune (hF.asked_inv heth).now_le_ms
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun
        exact ⟨placesLinkStateRel_owed_append f hs1.1, hs1.2.1, hs1.2.2⟩
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨o_ent, hent, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨after1, hlearn, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨s2, happ, hrun⟩ := Library.bind_ok_inv hrun
        have hslla_reaches : ∀ mac, rd.slla = some mac →
            BroadcastFreeReaches p vF (core.num.U128.to_be_bytes env.source).val mac.val := fun mac hmac => by
          obtain ⟨opts, rest, hdrop⟩ := hslla mac hmac
          exact Or.inr (Or.inr (Or.inr ⟨f, hheard, Or.inr ⟨before, icmp, hcar6, by omega, by omega,
            Or.inl hsrc.symm, 1#u8, opts, rest, Or.inl rfl, hdrop⟩⟩))
        have hstep_ok : PlacesApply6StepOk p vF s1 s.now env.source after1 nd.NO_ACTIONS := by
          have hkeep_or_stale : ∀ en, after1 = some en →
              (o_ent = some en) ∨ (en.reach = .Stale ∧ rd.slla = some en.link) := by
            intro en hen; unfold nd.ns_learn at hlearn
            by_cases hz : env.source = 0#u128
            · rw [ite_eq_left hz] at hlearn; exact Or.inl ((Library.ok_inj hlearn).trans hen)
            · rw [ite_eq_right hz] at hlearn
              cases hsll : rd.slla with
              | none => rw [hsll] at hlearn; exact Or.inl ((Library.ok_inj hlearn).trans hen)
              | some link =>
                rw [hsll] at hlearn
                cases o_ent with
                | none =>
                  obtain rfl := Option.some.inj ((Library.ok_inj hlearn).trans hen)
                  exact Or.inr ⟨rfl, rfl⟩
                | some e0 =>
                  obtain ⟨bh, _, hlearn⟩ := Library.bind_ok_inv hlearn
                  cases bh with
                  | true =>
                    rw [ite_eq_left rfl] at hlearn
                    exact Or.inl ((Library.ok_inj hlearn).trans hen)
                  | false =>
                    rw [ite_eq_right Bool.false_ne_true] at hlearn
                    obtain rfl := Option.some.inj ((Library.ok_inj hlearn).trans hen)
                    exact Or.inr ⟨rfl, rfl⟩
          exact
            { addr_valid := fun _ _ _ => ⟨hsrc_ne1, hsrc_nmc⟩
              unreach_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
              solicit_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
              unicast_probe := fun hc => by simp [LinkEffect.no_actions_eq] at hc
              link_reaches := fun en hen hni => by
                rcases hkeep_or_stale en hen with ho | ⟨_, hsll⟩
                · exact places_entry_resolved_reaches hs1.1 hs1.2.1 (ho ▸ hent) hni
                · exact hslla_reaches en.link hsll
              delay_ok := fun en hen hdel => by
                rcases hkeep_or_stale en hen with ho | ⟨hst', _⟩
                · obtain ⟨b0, hb0, hb0a, hb0nz, hb0f, hb0e⟩ := places_entry_some_row (ho ▸ hent)
                  rw [← hb0a]; exact (hs1.1.wanted_inv hs1.2.1).delay_wanted b0 hb0 hb0nz hb0f (hb0e ▸ hdel)
                · rw [hst'] at hdel; cases hdel
              probe_ok := fun en hen hpr => by
                rcases hkeep_or_stale en hen with ho | ⟨hst', _⟩
                · obtain ⟨b0, hb0, hb0a, _, hb0f, hb0e⟩ := places_entry_some_row (ho ▸ hent)
                  exact ⟨fun _ _ _ _ _ hc => by simp [LinkEffect.no_actions_eq] at hc,
                    fun habs => (habs b0 hb0 hb0a hb0f (hb0e ▸ hpr)).elim⟩
                · rw [hst'] at hpr; cases hpr
              inc_ok := fun en hen hinc => by
                rcases hkeep_or_stale en hen with ho | ⟨hst', _⟩
                · obtain ⟨b0, hb0, hb0a, hb0nz, hb0f, hb0e⟩ := places_entry_some_row (ho ▸ hent)
                  obtain ⟨_, _, _, hmc, _, _, _, _, _, _, hne1, hmtu, _, _⟩ :=
                    (hs1.1.lookup_inv hs1.2.1).v6_lookups b0 hb0 hb0nz hb0f (hb0e ▸ hinc)
                  exact ⟨⟨hb0a ▸ hmc, hb0a ▸ hne1, hmtu⟩,
                    fun _ _ _ _ _ hc => by simp [LinkEffect.no_actions_eq] at hc,
                    fun habs => (habs b0 hb0 hb0a hb0f (hb0e ▸ hinc)).elim⟩
                · rw [hst'] at hinc; cases hinc }
        obtain ⟨hs2, hs2_eth, hs2_now⟩ := places_apply6_eth_preserves hs1.1 hs1.2.1 hstep_ok happ
        let s2d := s2
        have hs2d : PlacesLinkStateRel p set vF s2d ∧ s2d.medium = .Ethernet ∧ s2d.now = s2.now :=
          ⟨hs2, hs2_eth, rfl⟩
        obtain ⟨reply, hreply, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨o1, hrl, hrun⟩ := Library.bind_ok_inv hrun
        cases o1 with
        | none =>
          obtain rfl := Library.ok_inj hrun
          exact ⟨placesLinkStateRel_owed_append f hs2d.1, hs2d.2.1, hs2d.2.2.trans (hs2_now.trans hs1.2.2)⟩
        | some dstMac =>
          dsimp only at hrun
          obtain ⟨opt, hopt, hrun⟩ := Library.bind_ok_inv hrun
          have hrep_fields : reply.destination = (if env.source = 0#u128 then nd.ALL_NODES else env.source) ∧
              reply.solicited = decide (env.source ≠ 0#u128) ∧ reply.tlla = some s2d.address := by
            unfold nd.na_reply at hreply
            simp only [Bool.or_true, ↓reduceIte, Std.bind_ok] at hreply
            by_cases hz : env.source = 0#u128
            · rw [ite_eq_left hz] at hreply
              obtain ⟨_, _, hreply⟩ := Library.bind_ok_inv hreply
              rw [Std.bind_ok] at hreply
              obtain rfl := Library.ok_inj hreply; simp [hz, s2d]
            · rw [ite_eq_right hz] at hreply
              obtain ⟨_, _, hreply⟩ := Library.bind_ok_inv hreply
              rw [Std.bind_ok] at hreply
              obtain rfl := Library.ok_inj hreply; simp [hz, s2d]
          have hopt_tgt : opt = .Target := by
            rw [hrep_fields.2.2] at hopt; simp [core.option.Option.is_some] at hopt; exact hopt.symm
          have hdst_eq : (core.num.U128.to_be_bytes reply.destination).val =
              (if part before 8 16 = Wire.beBytes 16 0
                then [0xff#u8, 2#u8] ++ List.replicate 13 0#u8 ++ [1#u8]
                else part before 8 16) := by
            rw [hrep_fields.1, hsrc]
            by_cases hz : env.source = 0#u128
            · have hz_bytes : (core.num.U128.to_be_bytes env.source).val = Wire.beBytes 16 0 := by
                rw [hz, LinkLayerNdWire.to_be_bytes16_val]; decide
              rw [ite_eq_left hz, ite_eq_left hz_bytes, all_nodes_bytes]; rfl
            · have hnz_bytes : (core.num.U128.to_be_bytes env.source).val ≠ Wire.beBytes 16 0 := by
                intro heq; apply hz
                have h0 : (core.num.U128.to_be_bytes 0#u128).val = Wire.beBytes 16 0 := by
                  rw [LinkLayerNdWire.to_be_bytes16_val]; decide
                have harr : core.num.U128.to_be_bytes env.source = core.num.U128.to_be_bytes 0#u128 :=
                  (Std.Array.eq_iff _ _).mpr (heq.trans h0.symm)
                have hfr := congrArg core.num.U128.from_be_bytes harr
                simpa [AddressOctets.u128_from_to] using hfr
              rw [ite_eq_right hz, ite_eq_right hnz_bytes]
          have hto_reaches : BroadcastFreeReaches p vF (core.num.U128.to_be_bytes reply.destination).val dstMac.val := by
            cases (LinkEffect.reply_link_effect Effect.Places.placesMem s2d reply.destination rd.slla (some dstMac)).mp hrl with
            | allNodes hall hgrp => rw [hall]; exact all_nodes_group_reaches p vF hgrp
            | fromSlla hnotall hsll =>
              have hdst_src : reply.destination = env.source := by
                rw [hrep_fields.1] at hnotall ⊢
                by_cases hz : env.source = 0#u128
                · rw [ite_eq_left hz] at hnotall; exact absurd rfl hnotall
                · rw [ite_eq_right hz]
              rw [hdst_src]; exact hslla_reaches dstMac hsll
            | fromCache _ _ hres =>
              have hres' : nd.Nd.resolved Effect.Places.placesMem s2d.nd
                  (core.num.U128.from_be_bytes (core.num.U128.to_be_bytes reply.destination)) = ok (some dstMac) := by
                rw [AddressOctets.u128_from_to]; exact hres
              exact hs2d.1.v6_resolved_reaches hs2d.2.1 (core.num.U128.to_be_bytes reply.destination) dstMac hres'
          have hans_tgt : vF.AnswersFor p (core.num.U128.to_be_bytes target).val :=
            ho0_addr ▸ (hF.own_inv heth).v6_answers at_.val hat_lt own hown_get
          have htgt_val : target ≠ 0#u128 ∧ target ≠ 1#u128 ∧
              (core.num.U128.to_be_bytes target).val.getD 0 0#u8 ≠ 255#u8 :=
            ho0_addr ▸ (hF.own_inv heth).v6_valid at_.val hat_lt own hown_get
          have hdst_val : reply.destination ≠ 0#u128 ∧ reply.destination ≠ 1#u128 ∧
              (reply.solicited = true → (core.num.U128.to_be_bytes reply.destination).val.getD 0 0#u8 ≠ 255#u8) := by
            rw [hrep_fields.1, hrep_fields.2.1]
            by_cases hz : env.source = 0#u128
            · rw [ite_eq_left hz]
              refine ⟨by unfold nd.ALL_NODES fictionet_proto_link.ndp.ALL_NODES; decide,
                by unfold nd.ALL_NODES fictionet_proto_link.ndp.ALL_NODES; decide,
                fun hc => by simp [hz] at hc⟩
            · rw [ite_eq_right hz]; exact ⟨hz, hsrc_ne1, fun _ => hsrc_nmc⟩
          have hmatch : ∀ (anyAt : When), OwedItemMatches p vF (.Nd
              { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target,
                source := target, destination := reply.destination, «to» := dstMac, option := opt,
                anycast_at := anyAt }) f := fun anyAt =>
            ⟨reply.router, reply.solicited, reply.overrides, target, before, icmp,
              rfl, rfl, hopt_tgt, htgt_val.1, htgt_val.2.1, htgt_val.2.2,
              hdst_val.1, hdst_val.2.1, hdst_val.2.2, hans_tgt, hcar6, hb0, hpt, hdst_eq, hto_reaches⟩
          cases h_any : own.anycast with
          | true =>
            rw [h_any, ite_eq_left rfl] at hrun
            obtain ⟨⟨_, s3⟩, howe, hrun⟩ := Library.bind_ok_inv hrun
            simp only [Std.uncurry_apply_pair] at hrun; obtain rfl := Library.ok_inj hrun
            obtain ⟨hs3, hs3_eth, hs3_now⟩ := places_owe_nd_eth_preserves hs2d.1 hs2d.2.1 (hmatch _) howe
            exact ⟨hs3, hs3_eth, hs3_now.trans (hs2d.2.2.trans (hs2_now.trans hs1.2.2))⟩
          | false =>
            rw [h_any, ite_eq_right Bool.false_ne_true] at hrun
            obtain ⟨⟨_, s3⟩, howe, hrun⟩ := Library.bind_ok_inv hrun
            simp only [Std.uncurry_apply_pair] at hrun; obtain rfl := Library.ok_inj hrun
            obtain ⟨hs3, hs3_eth, hs3_now⟩ := places_owe_nd_eth_preserves hs2d.1 hs2d.2.1 (hmatch _) howe
            exact ⟨hs3, hs3_eth, hs3_now.trans (hs2d.2.2.trans (hs2_now.trans hs1.2.2))⟩

private theorem places_advertised_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {f : Octets} {before icmp : Octets} {env : ndwire.Envelope}
    {router solicited overrides : Bool} {target : U128} {tlla : Option (Std.Array U8 6#usize)}
    {optNonce : Option Octets} {hasSlla : Bool} {flags : Nat}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hnow : s.now.val = v.ms)
    (hpre : EthConflictsPrefix p v f)
    (hsrc_ne1 : env.source ≠ 1#u128)
    (hsrc_nmc : (core.num.U128.to_be_bytes env.source).val.getD 0 0#u8 ≠ 255#u8)
    (hlist : v.listens6 p (core.num.U128.to_be_bytes env.destination).val = true)
    (hheard : (p, f) ∈ v.heard)
    (hcar6 : Carries6 f before icmp)
    (hb0 : byte icmp 0 = 136)
    (hpt : part icmp 8 16 = (core.num.U128.to_be_bytes target).val)
    (htlla : ∀ mac, tlla = some mac → ∃ opts rest, icmp.drop 8 = opts ++ [2#u8, 1#u8] ++ mac.val ++ rest)
    (hndm : ndMessage f = some (136, flags, (core.num.U128.to_be_bytes env.source).val,
      (core.num.U128.to_be_bytes env.destination).val, (core.num.U128.to_be_bytes target).val, optNonce, hasSlla))
    (hna_mc : byte (core.num.U128.to_be_bytes env.destination).val 0 ≠ 0xff ∨ flags / 64 % 2 = 0)
    (hfresh_dl : ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o →
      o.state = .Tentative → o.dad.sent ≠ 0#u32 → s.now.val < o.deadline.val)
    (hrun : discovery.Link.advertised Effect.Places.placesMem s s.now target (router, solicited, overrides) tlla = ok s') :
    PlacesLinkStateRel p set { v with failed := v.failed ++ readFailed v p set f } s' ∧
      s'.medium = .Ethernet ∧ s'.now = s.now := by
  let vF : View R := { v with failed := v.failed ++ readFailed v p set f }
  have htarget_ne_bytes : ∀ a : U128, a ≠ target →
      (core.num.U128.to_be_bytes target).val ≠ (core.num.U128.to_be_bytes a).val := fun a hne heq =>
    hne (by
      have := congrArg core.num.U128.from_be_bytes ((Std.Array.eq_iff _ _).mpr heq.symm)
      simpa [AddressOctets.u128_from_to] using this)
  have htlla_reaches : ∀ mac, tlla = some mac →
      BroadcastFreeReaches p vF (core.num.U128.to_be_bytes target).val mac.val := fun mac hmac => by
    obtain ⟨opts, rest, hdrop⟩ := htlla mac hmac
    exact Or.inr (Or.inr (Or.inr ⟨f, hheard, Or.inr ⟨before, icmp, hcar6, by omega, by omega,
      Or.inr hpt.symm, 2#u8, opts, rest, Or.inr rfl, hdrop⟩⟩))
  have hna_apply : ∀ {e after actions conf},
      PlacesLinkStateRel p set vF s →
      nd.Nd.entry Effect.Places.placesMem s.nd target = ok e →
      nd.na_update router solicited overrides tlla e = ok (after, actions) →
      discovery.Link.apply6 Effect.Places.placesMem s s.now target after actions conf = ok s' →
      PlacesLinkStateRel p set vF s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now := by
    intro e after actions conf hF hent hna happ
    have hna_props :
        actions.queued ≠ .Unreachable ∧ actions.solicit = .Nothing ∧
        (∀ en, after = some en →
          ∃ e0, e = some e0 ∧
            (en.reach ≠ .Incomplete → en.link = e0.link ∧ e0.reach ≠ .Incomplete ∨ tlla = some en.link) ∧
            (en.reach = .Delay → e0.reach = .Delay) ∧
            (en.reach = .Probe → e0.reach = .Probe) ∧
            (en.reach = .Incomplete → e0.reach = .Incomplete)) := by
      unfold nd.na_update at hna
      cases e with
      | none =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hna
        exact ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq], fun _ hc => by cases hc⟩
      | some e0 =>
        obtain ⟨⟨ir, _⟩, hir, hna⟩ := Library.bind_ok_inv hna; simp only [Std.uncurry_apply_pair] at hna
        have hir_eq : ir = e0.router := by cases h0 : e0.router <;> rw [h0] at hir <;> exact (Library.ok_pair_inj hir).1.symm
        obtain ⟨rts, _, hna⟩ := Library.bind_ok_inv hna
        obtain ⟨⟨rc, b1⟩, hrc, hna⟩ := Library.bind_ok_inv hna; simp only [Std.uncurry_apply_pair] at hna
        have hrc_eq : rc = e0.reach ∧ (b1 = true ↔ e0.reach = .Incomplete) := by
          cases h0 : e0.reach <;> rw [h0] at hrc <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrc <;> simp
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hna
          have he0_inc : e0.reach = .Incomplete := hrc_eq.2.mp rfl
          unfold nd.na_incomplete at hna
          cases ht : tlla with
          | none =>
            rw [ht] at hna; dsimp only at hna
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hna
            refine ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq], fun en hen => ?_⟩
            obtain rfl := Option.some.inj hen
            exact ⟨e0, rfl, fun hni => absurd (hrc_eq.1.trans he0_inc) hni,
              fun hdel => (by rw [hrc_eq.1, he0_inc] at hdel; cases hdel),
              fun hpr => (by rw [hrc_eq.1, he0_inc] at hpr; cases hpr),
              fun _ => he0_inc⟩
          | some link =>
            rw [ht] at hna; dsimp only at hna
            obtain ⟨rch, hrch, hna⟩ := Library.bind_ok_inv hna
            obtain ⟨_, _, hna⟩ := Library.bind_ok_inv hna
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hna
            have hrch_v : rch = .Reachable ∨ rch = .Stale := by
              cases solicited <;> simp at hrch <;> subst hrch <;> simp
            refine ⟨by simp, rfl, fun en hen => ?_⟩
            obtain rfl := Option.some.inj hen
            exact ⟨e0, rfl, fun _ => Or.inr rfl,
              fun hdel => (by rcases hrch_v with h1 | h1 <;> (rw [h1] at hdel; cases hdel)),
              fun hpr => (by rcases hrch_v with h1 | h1 <;> (rw [h1] at hpr; cases hpr)),
              fun hinc => (by rcases hrch_v with h1 | h1 <;> (rw [h1] at hinc; cases hinc))⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hna
          have he0_ni : e0.reach ≠ .Incomplete := fun hc => by cases (hrc_eq.2.mpr hc)
          unfold nd.na_complete at hna
          obtain ⟨⟨en1, changed⟩, hch, hna1⟩ := Library.bind_ok_inv hna; simp only [Std.uncurry_apply_pair] at hna1
          have hen1 : en1 = e0 := by
            cases ht : tlla <;> rw [ht] at hch
            · exact (Library.ok_pair_inj hch).1.symm.trans (by rw [hrc_eq.1, hir_eq])
            · obtain ⟨_, _, hch⟩ := Library.bind_ok_inv hch
              exact (Library.ok_pair_inj hch).1.symm.trans (by rw [hrc_eq.1, hir_eq])
          rw [hen1] at hna1
          obtain ⟨⟨en2, kept⟩, hkp, hna2⟩ := Library.bind_ok_inv hna1; simp only [Std.uncurry_apply_pair] at hna2
          have hkp_info : en2 = e0 ∧ (kept = e0.link ∨ tlla = some kept) := by
            cases ht : tlla <;> rw [ht] at hkp <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hkp
            · exact ⟨rfl, Or.inl rfl⟩
            · exact ⟨rfl, Or.inr rfl⟩
          rw [hkp_info.1] at hna2
          obtain ⟨act, hact, hna3⟩ := Library.bind_ok_inv hna2
          have hact_ok : act.queued ≠ .Unreachable ∧ act.solicit = .Nothing := by
            split at hact <;> obtain rfl := Library.ok_inj hact <;> simp [LinkEffect.no_actions_eq]
          obtain ⟨⟨en3, reach⟩, hreach, hna4⟩ := Library.bind_ok_inv hna3; simp only [Std.uncurry_apply_pair] at hna4
          have hreach_info : en3 = e0 ∧ (reach = .Reachable ∨ reach = .Stale ∨ reach = e0.reach) := by
            split at hreach
            · obtain ⟨⟨r1, b2⟩, hr1, hreach⟩ := Library.bind_ok_inv hreach; simp only [Std.uncurry_apply_pair] at hreach
              have hr1_eq : r1 = e0.reach := by cases h0 : e0.reach <;> rw [h0] at hr1 <;> exact (Library.ok_pair_inj hr1).1.symm
              obtain ⟨r2, hr2, hreach⟩ := Library.bind_ok_inv hreach
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hreach
              refine ⟨by rw [hr1_eq], ?_⟩
              split at hr2
              · obtain rfl := Library.ok_inj hr2; exact Or.inr (Or.inl rfl)
              · obtain rfl := Library.ok_inj hr2; exact Or.inr (Or.inr hr1_eq)
            · split at hreach
              · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hreach; exact ⟨rfl, Or.inl rfl⟩
              · split at hreach
                · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hreach; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
                · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hreach; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
          rw [hreach_info.1] at hna4
          obtain ⟨⟨en4, kept1⟩, hkp1, hna5⟩ := Library.bind_ok_inv hna4; simp only [Std.uncurry_apply_pair] at hna5
          have hkp1_info : en4 = e0 ∧ (kept1 = e0.link ∨ tlla = some kept1) := by
            split at hkp1 <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hkp1
            · exact ⟨rfl, Or.inl rfl⟩
            · exact ⟨rfl, hkp_info.2⟩
          rw [hkp1_info.1] at hna5
          have hfin : ∃ rt, after = some { reach, link := kept1, router := rt } ∧ actions = act := by
            split at hna5
            · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hna5; exact ⟨_, rfl, rfl⟩
            · obtain ⟨_, _, hna5⟩ := Library.bind_ok_inv hna5
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hna5; exact ⟨_, rfl, rfl⟩
          obtain ⟨rt, hafter_eq, rfl⟩ := hfin
          refine ⟨hact_ok.1, hact_ok.2, fun en hen => ?_⟩
          rw [hafter_eq] at hen; obtain rfl := Option.some.inj hen
          exact ⟨e0, rfl,
            fun _ => hkp1_info.2.elim (fun heq => Or.inl ⟨heq, he0_ni⟩) Or.inr,
            fun hdel => (by rcases hreach_info.2 with h1 | h1 | h1 <;> (rw [h1] at hdel; first | cases hdel | exact hdel)),
            fun hpr => (by rcases hreach_info.2 with h1 | h1 | h1 <;> (rw [h1] at hpr; first | cases hpr | exact hpr)),
            fun hinc => (by rcases hreach_info.2 with h1 | h1 | h1 <;> (rw [h1] at hinc; first | cases hinc | exact absurd hinc he0_ni))⟩
    obtain ⟨hnq, hns, hen_props⟩ := hna_props
    exact places_apply6_eth_preserves hF heth
      { addr_valid := fun en hen hne0 => by
          obtain ⟨e0, he0, _⟩ := hen_props en hen
          obtain ⟨b0, hb0, hb0a, _, _, _⟩ := places_entry_some_row (he0 ▸ hent)
          rw [← hb0a]; exact (hF.wanted_inv heth).cache_valid b0 hb0 (hb0a.symm ▸ hne0)
        unreach_ok := fun hc => absurd hc hnq
        solicit_ok := fun hc => absurd hns hc
        unicast_probe := fun hc => by rw [hns] at hc; cases hc
        link_reaches := fun en hen hni => by
          obtain ⟨e0, he0, hlk, _, _, _⟩ := hen_props en hen
          rcases hlk hni with ⟨heq, he0ni⟩ | htl
          · rw [heq]; exact places_entry_resolved_reaches hF heth (he0 ▸ hent) he0ni
          · exact htlla_reaches en.link htl
        delay_ok := fun en hen hdel => by
          obtain ⟨e0, he0, _, hde, _, _⟩ := hen_props en hen
          obtain ⟨b0, hb0, hb0a, hb0nz, hb0f, hb0e⟩ := places_entry_some_row (he0 ▸ hent)
          rw [← hb0a]; exact (hF.wanted_inv heth).delay_wanted b0 hb0 hb0nz hb0f (hb0e ▸ hde hdel)
        probe_ok := fun en hen hpr => by
          obtain ⟨e0, he0, _, _, hpe, _⟩ := hen_props en hen
          obtain ⟨b0, hb0, hb0a, _, hb0f, hb0e⟩ := places_entry_some_row (he0 ▸ hent)
          exact ⟨fun _ _ _ _ _ hc => absurd hns hc, fun habs => (habs b0 hb0 hb0a hb0f (hb0e ▸ hpe hpr)).elim⟩
        inc_ok := fun en hen hinc => by
          obtain ⟨e0, he0, _, _, _, hie⟩ := hen_props en hen
          obtain ⟨b0, hb0, hb0a, hb0nz, hb0f, hb0e⟩ := places_entry_some_row (he0 ▸ hent)
          obtain ⟨_, _, _, hmc, _, _, _, _, _, _, hne1, hmtu, _, _⟩ :=
            (hF.lookup_inv heth).v6_lookups b0 hb0 hb0nz hb0f (hb0e ▸ hie hinc)
          exact ⟨⟨hb0a ▸ hmc, hb0a ▸ hne1, hmtu⟩,
            fun _ _ _ _ _ hc => absurd hns hc, fun habs => (habs b0 hb0 hb0a hb0f (hb0e ▸ hie hinc)).elim⟩ } happ
  unfold discovery.Link.advertised at hrun
  obtain ⟨at_, hplace, hrun⟩ := Library.bind_ok_inv hrun
  by_cases hlt : at_ < s.nd.own_len
  · rw [ite_eq_left hlt] at hrun
    obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨o, ho, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, ho_get⟩ := places_slice_get_eq s.nd.own ho
    obtain ⟨o0, ho0_get, ho0_addr⟩ := places_own_place_found h.inv.own_len_le hlt hplace
    rw [ho_get] at ho0_get; obtain rfl := Option.some.inj ho0_get
    have hother_false : ∀ j < s.nd.own_len.val, j ≠ at_.val → ∀ o', s.nd.own.val[j]? = some o' →
        v.conflicts p f (core.num.U128.to_be_bytes o'.address).val = false := fun j hj hne o' hg =>
      conflicts_false_of_ndMessage_target_ne hndm (htarget_ne_bytes o'.address
        (ho0_addr ▸ (h.own_inv heth).own_nodup j at_.val hj hlt hne o' o hg ho_get))
    obtain ⟨⟨st, b⟩, hsb, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    cases hst : o.state with
    | Tentative =>
      rw [hst] at hsb; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb
      simp only [↓reduceIte] at hrun
      have hval_o := (h.own_inv heth).v6_valid at_.val hlt o ho_get
      have hconf : v.conflicts p f (core.num.U128.to_be_bytes o.address).val = true := by
        rw [conflicts_eq_of_prefix hpre hndm (core.num.U128.to_be_bytes o.address).property
          (fun hm => hval_o.2.2 (UScalar.eq_of_val_eq hm))]
        have hsrc_ne1_b : (core.num.U128.to_be_bytes env.source).val ≠ Wire.beBytes 16 1 := fun heq =>
          hsrc_ne1 (by
            have := (Std.Array.eq_iff _ _).mpr (heq.trans (CodecMeaning.u128_to_be_bytes 1#u128).symm)
            simpa [AddressOctets.u128_from_to] using congrArg core.num.U128.from_be_bytes this)
        have hsrc_nmc_b : byte (core.num.U128.to_be_bytes env.source).val 0 ≠ 0xff := fun hm =>
          hsrc_nmc (UScalar.eq_of_val_eq hm)
        rw [ho0_addr, beq_self_eq_true, bne_iff_ne.mpr hsrc_ne1_b, bne_iff_ne.mpr hsrc_nmc_b, hlist]
        simp only [Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
        exact Or.inr ⟨trivial, hna_mc⟩
      have hfail_mem : (p, (core.num.U128.to_be_bytes o.address).val) ∈ v.failed ++ readFailed v p set f :=
        mem_failed_append_readFailed h heth hnow hlt ho_get hst (hfresh_dl at_.val hlt o ho_get hst) hconf
      have hextra_other : ∀ j < s.nd.own_len.val, j ≠ at_.val → ∀ o', s.nd.own.val[j]? = some o' →
          o'.state ≠ .Duplicate → (p, (core.num.U128.to_be_bytes o'.address).val) ∉ readFailed v p set f := fun j hj hne o' hg hnd => by
        cases hsto : o'.state with
        | Duplicate => exact absurd hsto hnd
        | Assigned => exact assigned_not_mem_readFailed h heth hj hg hsto
        | Tentative =>
          intro hm; unfold readFailed at hm
          cases hmd : set.device.medium with
          | Ip => rw [hmd] at hm; cases hm
          | Ethernet =>
            rw [hmd] at hm
            obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
            have ha_eq : a = (core.num.U128.to_be_bytes o'.address).val := (Prod.mk.inj heq).2
            subst ha_eq
            have hc := (List.mem_filter.mp ha).2
            rw [hother_false j hj hne o' hg, Bool.and_false] at hc; cases hc
      exact places_found_duplicate_eth_preserves (readFailed v p set f) h heth hlt
        (fun o' hg => by rw [ho_get] at hg; obtain rfl := Option.some.inj hg; exact hst)
        readFailed_mem_own hextra_other
        (fun o' hg => by rw [ho_get] at hg; obtain rfl := Option.some.inj hg; exact hfail_mem) hrun
    | Assigned =>
      rw [hst] at hsb; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hrun
      obtain rfl := Library.ok_inj hrun
      have hF : PlacesLinkStateRel p set vF s :=
        placesLinkStateRel_readFailed_append_of_tentative h heth fun j hj o' hg hto =>
          hother_false j hj (fun heq => by subst heq; rw [ho_get] at hg; obtain rfl := Option.some.inj hg; rw [hst] at hto; cases hto) o' hg
      exact ⟨hF, heth, rfl⟩
    | Duplicate =>
      rw [hst] at hsb; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hrun
      obtain ⟨e, hent, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨⟨after1, acts⟩, hna, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      obtain ⟨conf, _, happ⟩ := Library.bind_ok_inv hrun
      have hF : PlacesLinkStateRel p set vF s :=
        placesLinkStateRel_readFailed_append_of_tentative h heth fun j hj o' hg hto =>
          hother_false j hj (fun heq => by subst heq; rw [ho_get] at hg; obtain rfl := Option.some.inj hg; rw [hst] at hto; cases hto) o' hg
      exact hna_apply hF hent hna happ
  · rw [ite_eq_right hlt] at hrun
    obtain ⟨e, hent, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨⟨after1, acts⟩, hna, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    obtain ⟨conf, _, happ⟩ := Library.bind_ok_inv hrun
    have hF : PlacesLinkStateRel p set vF s :=
      placesLinkStateRel_readFailed_append_of_tentative h heth fun j hj o' hg _ => by
        obtain ⟨owned, howned, _⟩ := Top.places_nd_owned_ok s.nd h.inv.own_len_le
        obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec h.inv.own_len_le howned
        obtain ⟨idx, hpost⟩ := LinkLayerNdCore.own_place_in_loop_spec owned target owned.length 0#usize (by scalar_tac) (by scalar_tac)
        have hop : nd.Nd.own_place Effect.Places.placesMem s.nd target = ok idx := by
          unfold nd.Nd.own_place nd.own_place_in; rw [howned, Std.bind_ok]; exact hpost.run
        obtain rfl := Library.ok_inj (hplace.symm.trans hop)
        have hnot_lt : ¬ (at_.val < s.nd.own_len.val) := hlt
        have hle_own := hpost.idx_le
        have hne_addr : o'.address ≠ target := fun heq => by
          have hnb := hpost.none_between j (Nat.zero_le _) (by simp [Slice.length] at holen; omega)
          rw [hoget j hj, hg, Option.map_some, heq] at hnb
          exact hnb rfl
        exact conflicts_false_of_ndMessage_target_ne hndm (htarget_ne_bytes o'.address hne_addr)
    exact hna_apply hF hent hna happ

/-- `discovery::Link::discovery` preserves `PlacesLinkStateRel` while appending `(p, f)` to `v.owed`
and `readFailed v p set f` to `v.failed` when `f` is already in `v.heard` and carries `data`. -/
theorem places_discovery_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {f : Octets} {from_ : Std.Array U8 6#usize} {data : Slice U8} {consumed : Bool}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hnow : s.now.val = v.ms)
    (hpre_fn : 1280 ≤ s.device_mtu.val → 60 ≤ f.length → EthConflictsPrefix p v f)
    (hheard : (p, f) ∈ v.heard) (hcar : EthCarries f 0x86dd data.val)
    (hrun : discovery.Link.discovery Effect.Places.placesMem s s.now from_ data = ok (consumed, s')) :
    PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)], failed := v.failed ++ readFailed v p set f } s' ∧
      s'.medium = .Ethernet ∧ s'.now = s.now := by
  have hwrap_f : ∀ {l : PLink}, PlacesLinkStateRel p set v l → l.medium = .Ethernet →
      (∀ a, v.conflicts p f a = false) →
      PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)], failed := v.failed ++ readFailed v p set f } l :=
    fun hl hle hf => placesLinkStateRel_readFailed_append_of_false (placesLinkStateRel_owed_append f hl) hle hf
  unfold discovery.Link.discovery at hrun
  obtain ⟨dis, hdis, hrun⟩ := Library.bind_ok_inv hrun
  cases dis with
  | true =>
    simp only [↓reduceIte] at hrun; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
    exact ⟨hwrap_f h heth (conflicts_false_of_ipv6_disabled h heth hdis), heth, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    have hmtu1280 : 1280 ≤ s.device_mtu.val := by
      rw [LinkEffect.ipv6_disabled_eq] at hdis
      have hnot := of_decide_eq_false (Library.ok_inj hdis)
      change ¬ s.device_mtu.val < nd.MIN_LINK_MTU.val at hnot
      rw [LinkEffect.min_link_mtu_eq] at hnot; scalar_tac
    obtain ⟨oenv, henv, hrun⟩ := Library.bind_ok_inv hrun
    cases oenv with
    | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
      exact ⟨hwrap_f h heth (conflicts_false_of_envelope_none hcar henv), heth, rfl⟩
    | some env =>
      obtain ⟨h40, hlt, hend, h65, hcar6, hsrc⟩ := envelope_to_carries6 hcar henv
      obtain ⟨s1, hs1_run, hrun⟩ := Library.bind_ok_inv hrun
      have hs1 : PlacesLinkStateRel p set v s1 ∧ s1.medium = .Ethernet ∧ s1.now = s.now ∧
          (∀ j < s1.nd.own_len.val, ∀ o, s1.nd.own.val[j]? = some o →
            o.state = .Tentative → o.dad.sent ≠ 0#u32 → s1.now.val < o.deadline.val) := by
        split at hs1_run
        · obtain ⟨ha, hb, hc⟩ := places_timers_eth_preserves h heth hs1_run (h.asked_inv heth).now_le_ms
          exact ⟨ha, hb, hc, places_timers_tentative_fresh h heth hnow hs1_run⟩
        · rename_i hlt_due
          obtain rfl := Library.ok_inj hs1_run
          refine ⟨h, heth, rfl, fun j hj o hg hst _ => ?_⟩
          have hdue := h.extra.due_le_dad j hj o hg hst
          have hlt' : s.now.val < s.due.val := by scalar_tac
          omega
      obtain ⟨bisr, hisr, hrun⟩ := Library.bind_ok_inv hrun
      have hbisr : bisr = true := Library.ok_inj (hisr.symm.trans Effect.Interface.places_is_router)
      subst hbisr; simp only [↓reduceIte] at hrun
      obtain ⟨⟨env1, toR⟩, hpair, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨btr, htr, hpair_ok⟩ := Library.bind_ok_inv hpair
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hpair_ok
      simp only [Std.uncurry_apply_pair] at hrun
      have htoR_imp : btr = true → env.destination = nd.ALL_ROUTERS := by
        intro ht; split at htr
        · assumption
        · rw [← Library.ok_inj htr] at ht; cases ht
      have htoR_false : env.destination = nd.ALL_ROUTERS → btr = false →
          byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0 ≠ 135 ∧
          byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0 ≠ 136 := by
        intro hdst hbf
        rw [ite_eq_left hdst] at htr
        obtain ⟨k, hk, hkm⟩ := Library.bind_ok_inv htr
        obtain ⟨k', hk', hkv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec data env.start (by change env.start.val < data.val.length; omega))
        obtain rfl := Library.ok_inj (hk.symm.trans hk')
        have hb0 : byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0 = k.val := by
          unfold byte; rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
            List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega), Option.getD_some, hkv]
        rw [hb0]
        constructor
        · intro heq
          have hk135 : k = 135#u8 := UScalar.eq_of_val_eq heq
          rw [hk135] at hkm; have := Library.ok_inj hkm; rw [hbf] at this; cases this
        · intro heq
          have hk136 : k = 136#u8 := UScalar.eq_of_val_eq heq
          rw [hk136] at hkm; have := Library.ok_inj hkm; rw [hbf] at this; cases this
      obtain ⟨b1, hlist1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨b2, hmc2, hrun⟩ := Library.bind_ok_inv hrun
      have hlist_eq : (b1 || decide (env.destination = nd.ALL_ROUTERS)) =
          v.listens6 p (core.num.U128.to_be_bytes env.destination).val :=
        places_listens_iff_listens6 hs1.1 hs1.2.1 ((congrArg UScalar.val hs1.2.2.1).trans hnow) hs1.2.2.2 hlist1
      have hmc_iff : b2 = true ↔ (core.num.U128.to_be_bytes env.source).val.getD 0 0#u8 = 255#u8 := by
        obtain ⟨hrun_m, _⟩ := LinkLayerNdCore.is_multicast_spec env.source
        have heq_b : b2 = decide (env.source.val / 2 ^ 120 = 255) := (Library.ok_inj (hrun_m.symm.trans hmc2)).symm
        rw [heq_b, decide_eq_true_eq, LinkLayerNdWire.to_be_bytes16_val]
        have hbyte0 : ((Wire.beBytes 16 env.source.val).getD 0 0#u8).val = (env.source.val / 2 ^ 120) % 256 := by
          simp [Wire.beBytes, Wire.byte]; exact BitVec.toNat_ofNat _ 8
        have hlt_b : env.source.val < 2 ^ 128 := env.source.hBounds
        constructor
        · intro h255; apply UScalar.eq_of_val_eq; rw [hbyte0, h255]; rfl
        · intro h255; have hv := congrArg UScalar.val h255; rw [hbyte0] at hv; simp at hv; omega
      split at hrun
      · rename_i hcond
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
        have hbad : v.listens6 p (core.num.U128.to_be_bytes env.destination).val = false ∨
            env.source = 1#u128 ∨ (core.num.U128.to_be_bytes env.source).val.getD 0 0#u8 = 255#u8 ∨
            (byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0 ≠ 135 ∧
             byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0 ≠ 136) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with (hnot | hs1e) | hb2t
          · have hb1f : b1 = false := by cases b1 <;> simp_all
            have hbtrf : btr = false := by cases btr <;> simp_all
            by_cases hdst : env.destination = nd.ALL_ROUTERS
            · exact Or.inr (Or.inr (Or.inr (htoR_false hdst hbtrf)))
            · left; rw [← hlist_eq, hb1f, decide_eq_false hdst]; rfl
          · exact Or.inr (Or.inl hs1e)
          · exact Or.inr (Or.inr (Or.inl (hmc_iff.mp hb2t)))
        exact ⟨hwrap_f hs1.1 hs1.2.1 (conflicts_false_of_envelope_guard hcar henv hend hbad),
          hs1.2.1, hs1.2.2.1⟩
      · have hcond : ¬ ((((¬ (b1 || btr)) || decide (env.source = 1#u128)) || b2) = true) := ‹_›
        have hlist_t : v.listens6 p (core.num.U128.to_be_bytes env.destination).val = true := by
          rw [← hlist_eq]
          cases hb1 : b1 with
          | true => rfl
          | false =>
            cases hbtr : btr with
            | true => rw [htoR_imp hbtr]; simp
            | false => exact absurd (by simp [hb1, hbtr]) hcond
        have hsrc_ne1 : env.source ≠ 1#u128 := fun heq => hcond (by simp [heq])
        have hb2_false : b2 = false := by cases b2 <;> simp_all
        have hsrc_nmc : (core.num.U128.to_be_bytes env.source).val.getD 0 0#u8 ≠ 255#u8 := fun h255 => by
          have := hmc_iff.mpr h255; rw [hb2_false] at this; cases this
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨ownSl, howned, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨ord, hread, hrun⟩ := Library.bind_ok_inv hrun
        have hnodup : (ownSl.val.map nd.Own.address).Nodup := by
          obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hs1.1.inv.own_len_le howned
          rw [List.nodup_iff_injective_getElem]
          intro ⟨i, hi⟩ ⟨j, hj⟩ heq
          simp only [Fin.mk.injEq]
          by_contra hne
          have hi' : i < s1.nd.own_len.val := by simp [Slice.length] at holen; simp at hi; omega
          have hj' : j < s1.nd.own_len.val := by simp [Slice.length] at holen; simp at hj; omega
          have hgi : s1.nd.own.val[i]? = some (ownSl.val[i]'(by simp at hi; exact hi)) := by
            rw [← hoget i hi', List.getElem?_eq_getElem (by simp at hi; exact hi)]
          have hgj : s1.nd.own.val[j]? = some (ownSl.val[j]'(by simp at hj; exact hj)) := by
            rw [← hoget j hj', List.getElem?_eq_getElem (by simp at hj; exact hj)]
          exact (hs1.1.own_inv hs1.2.1).own_nodup i j hi' hj' hne _ _ hgi hgj (by simpa using heq)
        cases ord with
        | none =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
          have htent_f := conflicts_false_of_read_none (p := p) (v := v) hcar henv h40 hlt hend h65 howned
            hs1.1.inv.own_len_le hnodup hread
          exact ⟨placesLinkStateRel_readFailed_append_of_tentative (placesLinkStateRel_owed_append f hs1.1) hs1.2.1 htent_f,
            hs1.2.1, hs1.2.2.1⟩
        | some rd =>
          obtain ⟨hhop255, hrs_wire, hns_wire, hna_wire, hother_wire⟩ := ndwire_read_wire_facts h40 hlt hend h65 hnodup hread
          obtain ⟨s2, hs2_run, hrun⟩ := Library.bind_ok_inv hrun
          have hs2 : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ s2.now = s.now ∧
              (∀ j < s2.nd.own_len.val, ∀ o, s2.nd.own.val[j]? = some o →
                o.state = .Tentative → o.dad.sent ≠ 0#u32 → s2.now.val < o.deadline.val) := by
            split at hs2_run
            · obtain ⟨ha, hb, hc⟩ := places_expire_anycast_owed_eth_preserves hs1.1 hs1.2.1 hs2_run
              have hke := LinkEffect.expire_anycast_owed_keeps_parts Effect.Places.placesMem hs2_run
              exact ⟨ha, hb, hc.trans hs1.2.2.1, fun j hj o hg hst hnz => by
                rw [hke.nd] at hj hg; rw [hke.now]; exact hs1.2.2.2 j hj o hg hst hnz⟩
            · obtain rfl := Library.ok_inj hs2_run; exact hs1
          cases hrh : rd.header with
          | RouterSolicitation =>
            rw [hrh] at hrun; dsimp only at hrun
            obtain ⟨s3, hrs, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
            have hne1356 := hother_wire (fun _ h => by rw [hrh] at h; cases h) (fun _ _ _ _ h => by rw [hrh] at h; cases h)
            have hcf : ∀ a, v.conflicts p f a = false :=
              conflicts_false_of_envelope_guard hcar henv hend (Or.inr (Or.inr (Or.inr hne1356)))
            have hF2 : PlacesLinkStateRel p set { v with failed := v.failed ++ readFailed v p set f } s2 :=
              placesLinkStateRel_readFailed_append_of_false hs2.1 hs2.2.1 hcf
            unfold discovery.Link.router_solicited at hrs
            obtain ⟨_, _, hrs⟩ := Library.bind_ok_inv hrs
            split at hrs
            · obtain rfl := Library.ok_inj hrs
              exact ⟨placesLinkStateRel_owed_append f hF2, hs2.2.1, hs2.2.2.1⟩
            · obtain ⟨o_ent, hent, hrs⟩ := Library.bind_ok_inv hrs
              obtain ⟨o1, hlearn, hrs⟩ := Library.bind_ok_inv hrs
              cases o1 with
              | none =>
                obtain rfl := Library.ok_inj hrs
                exact ⟨placesLinkStateRel_owed_append f hF2, hs2.2.1, hs2.2.2.1⟩
              | some entry =>
                obtain ⟨hb0, hslla⟩ := hrs_wire hrh
                have hslla_reaches : ∀ mac, rd.slla = some mac →
                    BroadcastFreeReaches p { v with failed := v.failed ++ readFailed v p set f }
                      (core.num.U128.to_be_bytes env.source).val mac.val := fun mac hmac => by
                  obtain ⟨opts, rest, hdrop⟩ := hslla mac hmac
                  exact Or.inr (Or.inr (Or.inr ⟨f, hheard, Or.inr ⟨_, _, hcar6, by omega, by omega,
                    Or.inl hsrc.symm, 1#u8, opts, rest, Or.inl rfl, hdrop⟩⟩))
                have hkeep_or_stale : o_ent = some entry ∨ (entry.reach = .Stale ∧ rd.slla = some entry.link) := by
                  unfold nd.ns_learn at hlearn
                  by_cases hz : env.source = 0#u128
                  · rw [ite_eq_left hz] at hlearn; exact Or.inl (Library.ok_inj hlearn)
                  · rw [ite_eq_right hz] at hlearn
                    cases hsll : rd.slla with
                    | none => rw [hsll] at hlearn; exact Or.inl (Library.ok_inj hlearn)
                    | some link =>
                      rw [hsll] at hlearn
                      cases o_ent with
                      | none => obtain rfl := Option.some.inj (Library.ok_inj hlearn); exact Or.inr ⟨rfl, rfl⟩
                      | some e0 =>
                        obtain ⟨bh, _, hlearn⟩ := Library.bind_ok_inv hlearn
                        cases bh with
                        | true => rw [ite_eq_left rfl] at hlearn; exact Or.inl (Library.ok_inj hlearn)
                        | false => rw [ite_eq_right Bool.false_ne_true] at hlearn; obtain rfl := Option.some.inj (Library.ok_inj hlearn); exact Or.inr ⟨rfl, rfl⟩
                have hstep_ok : PlacesApply6StepOk p { v with failed := v.failed ++ readFailed v p set f }
                    s2 s.now env.source (some { entry with router := .No }) nd.NO_ACTIONS :=
                  { addr_valid := fun _ _ _ => ⟨hsrc_ne1, hsrc_nmc⟩
                    unreach_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
                    solicit_ok := fun hc => by simp [LinkEffect.no_actions_eq] at hc
                    unicast_probe := fun hc => by simp [LinkEffect.no_actions_eq] at hc
                    link_reaches := fun en hen hni => by
                      obtain rfl := Option.some.inj hen
                      rcases hkeep_or_stale with ho | ⟨_, hsll⟩
                      · exact places_entry_resolved_reaches (en := entry) hF2 hs2.2.1 (ho ▸ hent) hni
                      · exact hslla_reaches entry.link hsll
                    delay_ok := fun en hen hdel => by
                      obtain rfl := Option.some.inj hen
                      rcases hkeep_or_stale with ho | ⟨hst', _⟩
                      · obtain ⟨b0, hb0, hb0a, hb0nz, hb0f, hb0e⟩ := places_entry_some_row (ho ▸ hent)
                        rw [← hb0a]; exact (hF2.wanted_inv hs2.2.1).delay_wanted b0 hb0 hb0nz hb0f (hb0e ▸ hdel)
                      · rw [hst'] at hdel; cases hdel
                    probe_ok := fun en hen hpr => by
                      obtain rfl := Option.some.inj hen
                      rcases hkeep_or_stale with ho | ⟨hst', _⟩
                      · obtain ⟨b0, hb0, hb0a, _, hb0f, hb0e⟩ := places_entry_some_row (ho ▸ hent)
                        exact ⟨fun _ _ _ _ _ hc => by simp [LinkEffect.no_actions_eq] at hc,
                          fun habs => (habs b0 hb0 hb0a hb0f (hb0e ▸ hpr)).elim⟩
                      · rw [hst'] at hpr; cases hpr
                    inc_ok := fun en hen hinc => by
                      obtain rfl := Option.some.inj hen
                      rcases hkeep_or_stale with ho | ⟨hst', _⟩
                      · obtain ⟨b0, hb0, hb0a, hb0nz, hb0f, hb0e⟩ := places_entry_some_row (ho ▸ hent)
                        obtain ⟨_, _, _, hmc, _, _, _, _, _, _, hne1, hmtu, _, _⟩ :=
                          (hF2.lookup_inv hs2.2.1).v6_lookups b0 hb0 hb0nz hb0f (hb0e ▸ hinc)
                        exact ⟨⟨hb0a ▸ hmc, hb0a ▸ hne1, hmtu⟩,
                          fun _ _ _ _ _ hc => by simp [LinkEffect.no_actions_eq] at hc,
                          fun habs => (habs b0 hb0 hb0a hb0f (hb0e ▸ hinc)).elim⟩
                      · rw [hst'] at hinc; cases hinc }
                obtain ⟨hs3, hs3_eth, hs3_now⟩ := places_apply6_eth_preserves hF2 hs2.2.1 hstep_ok hrs
                exact ⟨placesLinkStateRel_owed_append f hs3, hs3_eth, hs3_now.trans hs2.2.2.1⟩
          | RouterAdvertisement _ _ _ _ _ _ =>
            rw [hrh] at hrun; dsimp only at hrun
            obtain ⟨s3, hra, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
            unfold discovery.Link.router_advertised at hra
            rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hra
            obtain rfl := Library.ok_inj hra
            have hne1356 := hother_wire (fun _ h => by rw [hrh] at h; cases h) (fun _ _ _ _ h => by rw [hrh] at h; cases h)
            exact ⟨hwrap_f hs2.1 hs2.2.1 (conflicts_false_of_envelope_guard hcar henv hend (Or.inr (Or.inr (Or.inr hne1356)))),
              hs2.2.1, hs2.2.2.1⟩
          | Redirect _ _ =>
            rw [hrh] at hrun; dsimp only at hrun
            obtain ⟨s3, hred, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
            unfold discovery.Link.redirected at hred
            rw [Effect.Interface.places_is_router, Std.bind_ok, ite_eq_left rfl] at hred
            obtain rfl := Library.ok_inj hred
            have hne1356 := hother_wire (fun _ h => by rw [hrh] at h; cases h) (fun _ _ _ _ h => by rw [hrh] at h; cases h)
            exact ⟨hwrap_f hs2.1 hs2.2.1 (conflicts_false_of_envelope_guard hcar henv hend (Or.inr (Or.inr (Or.inr hne1356)))),
              hs2.2.1, hs2.2.2.1⟩
          | NeighborSolicitation target =>
            rw [hrh] at hrun; dsimp only at hrun
            obtain ⟨s3, hsol, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
            obtain ⟨hb0, hpt, hslla, h24, hb0u, hcode0, hptu, hcsum, optNonce, hasSlla, hopts, hzero_ns, hnonce_ns, hnonce_rev⟩ :=
              hns_wire target hrh
            have h60 : 60 ≤ f.length := by
              have hle := carried_length_le hcar
              simp [spec] at hle; simp at h24; omega
            have hndm := ndMessage_of_envelope_and_icmp hcar henv hend hhop255 h24 hcode0 hptu hcsum (hb0u.symm ▸ hopts)
            dsimp only at hndm; rw [hb0u] at hndm
            rw [← hs2.2.2.1] at hsol
            obtain ⟨hs3, hs3_eth, hs3_now⟩ :=
              places_solicited_eth_preserves hs2.1 hs2.2.1 ((congrArg UScalar.val hs2.2.2.1).trans hnow) (hpre_fn hmtu1280 h60) hlist_t hheard hcar6 hsrc hsrc_ne1
                hsrc_nmc hb0 hpt hslla hndm hzero_ns hnonce_ns hnonce_rev hs2.2.2.2 hsol
            exact ⟨hs3, hs3_eth, hs3_now.trans hs2.2.2.1⟩
          | NeighborAdvertisement router sol ov target =>
            rw [hrh] at hrun; dsimp only at hrun
            obtain ⟨s3, hadv, hrun⟩ := Library.bind_ok_inv hrun
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
            obtain ⟨hb0, hpt, htlla, h24, hb0u, hcode0, hptu, hcsum, ⟨optNonce, hasSlla, hopts⟩, hna_mc⟩ :=
              hna_wire router sol ov target hrh
            have h60 : 60 ≤ f.length := by
              have hle := carried_length_le hcar
              simp [spec] at hle; simp at h24; omega
            have hndm := ndMessage_of_envelope_and_icmp hcar henv hend hhop255 h24 hcode0 hptu hcsum (hb0u.symm ▸ hopts)
            dsimp only at hndm; rw [hb0u] at hndm
            rw [← hs2.2.2.1] at hadv
            obtain ⟨hs3, hs3_eth, hs3_now⟩ :=
              places_advertised_eth_preserves hs2.1 hs2.2.1 ((congrArg UScalar.val hs2.2.2.1).trans hnow) (hpre_fn hmtu1280 h60) hsrc_ne1 hsrc_nmc hlist_t hheard hcar6 hb0 hpt htlla
                hndm hna_mc hs2.2.2.2 hadv
            exact ⟨placesLinkStateRel_owed_append f hs3, hs3_eth, hs3_now.trans hs2.2.2.1⟩

end RouterProofs.Contained.Link
