import RouterProofs.Top.GlueSettlePresArrive
import LinkLayer.Effect.DropOwedArp
import LinkLayer.Effect.Discovery.DropOwedNa

/-! # `ExtraSettleInv` preservation for `Link::call`, `Used`, and `Port::new`

Proves `ExtraSettleInv` preservation across `Link::call` (`Address4`, `Address`,
`Confirm`, `Report`, `Parameters`), `Used::unanswered`, `Used::set_ip_addrs`,
and `Port::new` on `RouterLink`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem places_call_inv_local {now : U64} {l l' : PLink}
    {call : fictionet_interface_packets.LinkCall}
    {ans : fictionet_interface_packets.LinkAnswer}
    (hinv : PlacesLinkInv l)
    (hrun : Link.call Effect.Places.placesMem l now call = ok (ans, l')) :
    PlacesLinkInv l' := by
  cases call with
  | Address4 r =>
    exact (places_call_address_inv hinv (Or.inl ⟨r, rfl⟩) hrun).1
  | Address r =>
    exact (places_call_address_inv hinv (Or.inr ⟨r, rfl⟩) hrun).1
  | Confirm _ =>
    unfold Link.call at hrun
    simp only [LinkEffect.advance_eq, Std.bind_ok] at hrun
    obtain ⟨_, hconf, hok⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
    have hadv : PlacesLinkInv (LinkEffect.advancedLink l now) := placesLinkInv_copy hinv
    unfold discovery.Link.confirm6 at hconf
    obtain ⟨_, _, hconf⟩ := Library.bind_ok_inv hconf
    split at hconf
    · obtain rfl := Library.ok_inj hconf; exact hadv
    · obtain ⟨_, _, hconf⟩ := Library.bind_ok_inv hconf
      obtain ⟨⟨_, _⟩, _, hconf⟩ := Library.bind_ok_inv hconf
      simp only [Std.uncurry_apply_pair] at hconf
      exact (places_apply6_inv hadv hconf).1
  | Report _ =>
    unfold Link.call at hrun
    simp only [LinkEffect.advance_eq, Std.bind_ok] at hrun
    obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
    cases o <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun; exact placesLinkInv_copy hinv)
  | Parameters =>
    unfold Link.call at hrun
    simp only [LinkEffect.advance_eq, Std.bind_ok] at hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrun
    exact placesLinkInv_copy hinv

private theorem places_withdraw_own_extra_inv {s s' : PLink} {address : U128}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : discovery.Link.withdraw_own Effect.Places.placesMem s address = ok s') :
    ExtraSettleInv s' ∧ s'.nd.own_len.val ≤ s.nd.own_len.val ∧ s'.now = s.now ∧
      s'.medium = s.medium := by
  have hshift : ∀ (k : Nat) (arr arr' : Std.Array nd.Own 8#usize) (at_ : Usize),
      s.nd.own_len.val - at_.val = k → at_.val ≤ s.nd.own_len.val →
      (∀ j < s.nd.own_len.val, ∀ o, arr.val[j]? = some o → o.state = .Tentative →
        (o.refused = .Never ∧ o.dad.sent.val ≤ s.nd.dad_transmits.val ∧
          (0 < o.dad.sent.val →
            o.deadline.val = min (o.last.val + s.nd.retrans_ms.val) (U64.max - 1))) ∧
        (o.dad.sent = 0#u32 → o.deadline.val ≤ s.now.val)) →
      discovery.Link.withdraw_own_loop Effect.Places.placesMem arr s.nd.own_len at_ = ok arr' →
      ∀ j < s.nd.own_len.val, ∀ o, arr'.val[j]? = some o → o.state = .Tentative →
        (o.refused = .Never ∧ o.dad.sent.val ≤ s.nd.dad_transmits.val ∧
          (0 < o.dad.sent.val →
            o.deadline.val = min (o.last.val + s.nd.retrans_ms.val) (U64.max - 1))) ∧
        (o.dad.sent = 0#u32 → o.deadline.val ≤ s.now.val) := by
    intro k; induction k with
    | zero =>
      intro arr arr' at_ _ _ hdad hr
      rw [discovery.Link.withdraw_own_loop.eq_1] at hr
      obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
      have hi1v := Library.add_val hi1; have hone : (1#usize).val = 1 := rfl
      rw [ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; exact hdad
    | succ k ih =>
      intro arr arr' at_ _ _ hdad hr
      rw [discovery.Link.withdraw_own_loop.eq_1] at hr
      obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
      have hi1v := Library.add_val hi1; have hone : (1#usize).val = 1 := rfl
      by_cases hlt : i1 < s.nd.own_len
      · rw [ite_eq_left hlt] at hr
        obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
        change Array.Insts.CoreConvertAsRefSlice.as_ref arr = ok sl at hsl
        rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
        obtain ⟨nxt, hnxt, hr⟩ := Library.bind_ok_inv hr
        have hlen8 : i1.val < arr.to_slice.length := by
          have := hinv.own_len_le
          simp only [Slice.length, Array.val_to_slice, arr.property]; scalar_tac
        obtain ⟨nxt', hnxt', hnxt'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec arr.to_slice i1 hlen8)
        obtain rfl := Library.ok_inj (hnxt.symm.trans hnxt')
        have hnxt_get : arr.val[i1.val]? = some nxt := by
          have hl : i1.val < arr.val.length := by rw [arr.property]; have := hinv.own_len_le; scalar_tac
          rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hnxt'v.symm
        obtain ⟨⟨_, back⟩, hmut, hr⟩ := Library.bind_ok_inv hr
        change Array.Insts.CoreConvertAsMutSlice.as_mut arr = ok _ at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        obtain ⟨s2, hupd, hr⟩ := Library.bind_ok_inv hr
        have hlt_at : at_.val < arr.to_slice.length := by
          have := hinv.own_len_le
          simp only [Slice.length, Array.val_to_slice, arr.property]; scalar_tac
        obtain ⟨s2', hs2', hs2'v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec arr.to_slice at_ nxt hlt_at)
        obtain rfl := Library.ok_inj (hupd.symm.trans hs2')
        have hback : (LinkLayerState.arrayMutBack arr s2).val = arr.val.set at_.val nxt := by
          have hs : s2.val = arr.val.set at_.val nxt := by rw [hs2'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
          rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hs, List.length_set]; exact arr.property), hs]
        refine ih (LinkLayerState.arrayMutBack arr s2) arr' i1 (by omega) (by omega) ?_ hr
        intro j hj o hget hst; rw [hback] at hget
        by_cases hja : j = at_.val
        · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt_at)] at hget
          obtain rfl := Option.some.inj hget; exact hdad i1.val hlt nxt hnxt_get hst
        · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hdad j hj o hget hst
      · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact hdad
  unfold discovery.Link.withdraw_own at h
  obtain ⟨at_, hplace, h⟩ := Library.bind_ok_inv h
  have hat_le : at_.val ≤ s.nd.own_len.val := places_nd_own_place_le hinv.own_len_le hplace
  split at h
  · obtain rfl := Library.ok_inj h; exact ⟨hextra, Nat.le_refl _, rfl, rfl⟩
  · obtain ⟨t, hloop, h⟩ := Library.bind_ok_inv h
    obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, back⟩, hmut, h⟩ := Library.bind_ok_inv h
    change Array.Insts.CoreConvertAsMutSlice.as_mut t = ok _ at hmut
    rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
    obtain ⟨s1, hupd, h⟩ := Library.bind_ok_inv h
    simp only [lift, Std.bind_ok] at h
    obtain ⟨due', hnext, h⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h
    have hiv := Library.sub_val hi; have hone : (1#usize).val = 1 := rfl
    have hlt_i : i.val < t.to_slice.length := by
      have := hinv.own_len_le
      simp only [Slice.length, Array.val_to_slice, t.property]; scalar_tac
    obtain ⟨s1', hs1', hs1'v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec t.to_slice i nd.NO_OWN hlt_i)
    obtain rfl := Library.ok_inj (hupd.symm.trans hs1')
    have hback : (LinkLayerState.arrayMutBack t s1).val = t.val.set i.val nd.NO_OWN := by
      have hs : s1.val = t.val.set i.val nd.NO_OWN := by rw [hs1'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hs, List.length_set]; exact t.property), hs]
    have hdad_t := hshift (s.nd.own_len.val - at_.val) s.nd.own t at_ rfl hat_le
      (fun j hj o hget hst => ⟨hextra.own_dad_inv j hj o hget hst, hextra.own_dad_zero_deadline j hj o hget hst⟩) hloop
    have hilen : i.val ≤ 8 := by have := hinv.own_len_le; omega
    obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := places_next_due_le_dad_and_ns hilen hnext
    refine ⟨{ hextra with
      own_dad_inv := by
        intro j hj o hget hst; dsimp only at hj; rw [hback] at hget
        rw [List.getElem?_set_ne (by omega : i.val ≠ j)] at hget
        exact (hdad_t j (by omega) o hget hst).1
      own_dad_zero_deadline := by
        intro j hj o hget hst hz; dsimp only at hj; rw [hback] at hget
        rw [List.getElem?_set_ne (by omega : i.val ≠ j)] at hget
        exact (hdad_t j (by omega) o hget hst).2 hz
      due_le_dad := hdue_dad
      due_le_cache := hdue_cache
      due_le_ns := hdue_ns
      due_le_ns_tentative := hdue_ns_t }, by dsimp only; omega, rfl, rfl⟩

/-- `Link::call` preserves `ExtraSettleInv`. -/
theorem places_call_extra_inv {s s' : PLink} {now : U64}
    {call : fictionet_interface_packets.LinkCall}
    {ans : fictionet_interface_packets.LinkAnswer}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.call Effect.Places.placesMem s now call = ok (ans, s')) :
    ExtraSettleInv s' := by
  unfold Link.call at h
  obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
  have hi1 := Effect.Interface.places_advance_inv hinv hadv
  have hx1 := places_advance_extra_inv hextra hadv
  cases call with
  | Report _ =>
    obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
    cases o <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hx1)
  | Parameters =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hx1
  | Address4 req =>
    obtain ⟨s2, ha4, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    unfold Link.address4 at ha4
    cases req with
    | Install _ =>
      obtain ⟨_, _, ha4⟩ := Library.bind_ok_inv ha4
      obtain ⟨⟨_, back⟩, _, ha4⟩ := Library.bind_ok_inv ha4; simp only [Std.uncurry_apply_pair] at ha4
      split at ha4
      · obtain ⟨_, _, ha4⟩ := Library.bind_ok_inv ha4
        obtain ⟨_, _, ha4⟩ := Library.bind_ok_inv ha4
        obtain ⟨_, _, ha4⟩ := Library.bind_ok_inv ha4
        obtain rfl := Library.ok_inj ha4; exact extraSettleInv_copy hx1 (h14 := hx1.now_lt_max)
      · split at ha4
        · obtain ⟨sl2, _, ha4⟩ := Library.bind_ok_inv ha4
          obtain ⟨i1, _, ha4⟩ := Library.bind_ok_inv ha4
          let sMid : PLink := { s1 with addresses := back sl2, addresses_len := i1 }
          obtain ⟨_, rfl, hdue⟩ := places_rearm_arp_le_pending (s := sMid) ha4
          exact { hx1 with
            arp_due_le_pending := fun haddr j hj n hget hp hw =>
              Nat.le_trans (hdue haddr j hj n hget hp hw) (Nat.le_max_right _ _) }
        · obtain rfl := Library.ok_inj ha4; exact extraSettleInv_copy hx1 (h14 := hx1.now_lt_max)
    | Withdraw _ =>
      unfold Link.withdraw4 at ha4
      obtain ⟨s3, hdrop, ha4⟩ := Library.bind_ok_inv ha4
      have hx3 : ExtraSettleInv s3 := by
        rw [LinkEffect.drop_owed_arp_frame Effect.Places.placesMem hdrop]
        exact extraSettleInv_copy hx1 (h14 := hx1.now_lt_max)
      obtain ⟨_, _, ha4⟩ := Library.bind_ok_inv ha4
      split at ha4
      · obtain rfl := Library.ok_inj ha4; exact hx3
      · obtain ⟨⟨_, back⟩, _, ha4⟩ := Library.bind_ok_inv ha4; simp only [Std.uncurry_apply_pair] at ha4
        obtain ⟨_, _, ha4⟩ := Library.bind_ok_inv ha4
        obtain ⟨i, _, ha4⟩ := Library.bind_ok_inv ha4
        obtain ⟨places2, _, ha4⟩ := Library.bind_ok_inv ha4
        let sMid : PLink := { s3 with addresses := back places2, addresses_len := i }
        obtain ⟨_, rfl, hdue⟩ := places_rearm_arp_le_pending (s := sMid) ha4
        exact { hx3 with
          arp_due_le_pending := fun haddr j hj n hget hp hw =>
            Nat.le_trans (hdue haddr j hj n hget hp hw) (Nat.le_max_right _ _) }
  | Confirm confirm =>
    obtain ⟨s2, hconf, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    unfold discovery.Link.confirm6 at hconf
    obtain ⟨_, _, hconf⟩ := Library.bind_ok_inv hconf
    split at hconf
    · obtain rfl := Library.ok_inj hconf; exact hx1
    · obtain ⟨before, hentry, hconf⟩ := Library.bind_ok_inv hconf
      obtain ⟨⟨after1, actions⟩, hnud, hconf⟩ := Library.bind_ok_inv hconf; simp only [Std.uncurry_apply_pair] at hconf
      by_cases hmed1 : s1.medium = .Ip
      · unfold nd.Nd.entry at hentry
        obtain ⟨at_, hplace, hentry⟩ := Library.bind_ok_inv hentry
        obtain ⟨sl, hsl, hentry⟩ := Library.bind_ok_inv hentry
        change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsl
        rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
        have hlen8 : Slice.len s1.nd.cache.to_slice = 8#usize :=
          UScalar.eq_of_val_eq (by rw [Slice.len_val]; simp only [Slice.length, Array.val_to_slice, s1.nd.cache.property])
        obtain ⟨hle, hfound, _⟩ := places_nd_place_spec hplace
        have hat8 : at_ = 8#usize := by
          by_contra hne8
          have hlt8 : at_.val < 8 := by
            have : at_.val ≠ 8 := fun hc => hne8 (UScalar.eq_of_val_eq hc)
            omega
          obtain ⟨ha0, hmap⟩ := hfound hlt8
          cases hg : s1.nd.cache.val[at_.val]? with
          | none => rw [hg] at hmap; cases hmap
          | some n =>
            rw [hg] at hmap
            have hna : n.address = confirm.neighbor := Option.some.inj hmap
            exact ha0 (hna.symm.trans (hx1.ip_cache_empty hmed1 at_.val hlt8 n hg))
        rw [hlen8, hat8, ite_eq_left rfl] at hentry
        obtain rfl := Library.ok_inj hentry
        rw [LinkEffect.nud_step_none_confirm] at hnud
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnud
        cases (LinkEffect.apply6_effect Effect.Places.placesMem s1 s1.now confirm.neighbor none nd.NO_ACTIONS .Yes s2).mp hconf with
        | unreachable _ hunr _ => simp [LinkEffect.no_actions_eq] at hunr
        | @kept s1a pl len hsettle hrest =>
          have hs1a_eq : s1a = s1 := by
            cases hsettle.routers with
            | keep _ => rfl
            | remove hrem _ => simp [LinkEffect.no_actions_eq] at hrem
          subst hs1a_eq
          have hlen8' : len = 8#usize := by
            have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs
            exact (Library.ok_inj hs).symm
          subst hlen8'
          have hpl8 : pl = 8#usize := (Library.ok_inj (hsettle.place.symm.trans hplace)).trans hat8
          cases hrest with
          | absent _ => exact hx1
          | forget hlt _ => exact absurd hlt.1 (by rw [hpl8]; scalar_tac)
      · refine (places_apply6_extra_inv hx1 hmed1 ?_ ?_ hconf).1
        · intro hc
          cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
          | absent _ | confirmReachable _ _ => simp [LinkEffect.no_actions_eq] at hc
          | confirmSame _ hsame => rw [LinkEffect.same_eq] at hsame; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hsame; simp [LinkEffect.no_actions_eq] at hc
        · intro hc
          cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
          | absent _ | confirmReachable _ _ => simp [LinkEffect.no_actions_eq] at hc
          | confirmSame _ hsame => rw [LinkEffect.same_eq] at hsame; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hsame; simp [LinkEffect.no_actions_eq] at hc
  | Address req =>
    obtain ⟨s2, hreq, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    unfold discovery.Link.request at hreq
    cases req with
    | Withdraw addr =>
      dsimp only at hreq
      unfold discovery.Link.withdraw at hreq
      obtain ⟨s3, hdrop, hwd⟩ := Library.bind_ok_inv hreq
      obtain ⟨s3', hs3', hi3, _⟩ := places_drop_owed_na_ok_inv s1 addr hi1
      obtain rfl := Library.ok_inj (hdrop.symm.trans hs3')
      have hk := LinkEffect.drop_owed_na_keeps_parts Effect.Places.placesMem hdrop
      have hx3 : ExtraSettleInv s3 := extraSettleInv_copy hx1 hk.nd_enabled hk.nd_solicit_at
        hk.nd_dad_transmits hk.neighbours hk.neighbour_hint hk.nd_cache hk.nd_own hk.nd_own_len
        hk.nd_retrans_ms hk.nd_reachable_ms hk.medium (by rw [hk.now]) (by rw [hk.due])
        (hk.now ▸ hx1.now_lt_max) hk.addresses_len (by rw [hk.arp_due])
      exact (places_withdraw_own_extra_inv hi3 hx3 hwd).1
    | Install addr anycast pref val =>
      dsimp only at hreq
      split at hreq
      · obtain rfl := Library.ok_inj hreq; exact hx1
      · unfold discovery.Link.install at hreq
        obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
        obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
        split at hreq
        · obtain rfl := Library.ok_inj hreq; exact hx1
        · obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
          obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
          obtain ⟨s3, hs3, hreq⟩ := Library.bind_ok_inv hreq
          have h3 : PlacesLinkInv s3 ∧ ExtraSettleInv s3 ∧ s3.now = s1.now := by
            split at hs3
            · obtain rfl := Library.ok_inj hs3; exact ⟨hi1, hx1, rfl⟩
            · obtain ⟨s3', hs3', hi3, _⟩ := places_drop_owed_na_ok_inv s1 addr hi1
              obtain rfl := Library.ok_inj (hs3.symm.trans hs3')
              have hk := LinkEffect.drop_owed_na_keeps_parts Effect.Places.placesMem hs3
              refine ⟨hi3,
                extraSettleInv_copy hx1 hk.nd_enabled hk.nd_solicit_at hk.nd_dad_transmits
                  hk.neighbours hk.neighbour_hint hk.nd_cache hk.nd_own hk.nd_own_len
                  hk.nd_retrans_ms hk.nd_reachable_ms hk.medium (by rw [hk.now]) (by rw [hk.due])
                  (hk.now ▸ hx1.now_lt_max) hk.addresses_len (by rw [hk.arp_due]),
                hk.now⟩
          obtain ⟨s4, hwd, hreq⟩ := Library.bind_ok_inv hreq
          obtain ⟨hx4, _, hnow4, _⟩ := places_withdraw_own_extra_inv h3.1 h3.2.1 hwd
          obtain ⟨_, _, hreq⟩ := Library.bind_ok_inv hreq
          split at hreq
          · obtain rfl := Library.ok_inj hreq; exact hx4
          · obtain ⟨⟨m, eth⟩, hme, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
            have hme_eq : m = s4.medium ∧ (eth = true ↔ s4.medium = .Ethernet) := by
              cases hm : s4.medium <;> rw [hm] at hme <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hme <;> simp
            obtain ⟨⟨e, b2⟩, heb, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
            rw [hx4.enabled_yes] at heb
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj heb
            obtain ⟨s5, hs5, hreq⟩ := Library.bind_ok_inv hreq
            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hs5
            obtain rfl := Library.ok_inj hs5
            have hnd4_eq : { s4.nd with enabled := nd.Enabled.Yes } = s4.nd := by rw [← hx4.enabled_yes]
            have hs5_eq : ({ s4 with medium := m, nd := { s4.nd with enabled := nd.Enabled.Yes } } : PLink) = s4 := by
              rw [hme_eq.1, hnd4_eq]
            rw [hs5_eq] at hreq
            obtain ⟨⟨own, s6⟩, hnew, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
            have hnew_ok : ExtraSettleInv s6 ∧ s6.medium = s4.medium ∧
                (own.state = .Tentative →
                  own.refused = .Never ∧ own.dad.sent = 0#u32 ∧
                  own.deadline.val ≤ s6.now.val ∧ s6.due.val ≤ own.deadline.val) := by
              unfold discovery.Link.new_own at hnew
              obtain ⟨⟨m1, b1⟩, hmb1, hnew⟩ := Library.bind_ok_inv hnew; simp only [Std.uncurry_apply_pair] at hnew
              have hm1_eq : m1 = s4.medium := by
                cases hm : s4.medium <;> rw [hm] at hmb1 <;> exact (Library.ok_pair_inj hmb1).1.symm
              obtain ⟨_, _, hnew⟩ := Library.bind_ok_inv hnew
              split at hnew
              · obtain ⟨at_, hat_, hnew⟩ := Library.bind_ok_inv hnew
                obtain ⟨⟨_, n1⟩, hdn, hnew⟩ := Library.bind_ok_inv hnew; simp only [Std.uncurry_apply_pair] at hnew
                obtain ⟨s6', hsch, hnew⟩ := Library.bind_ok_inv hnew
                obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnew
                have hnd_eq : n1 = { s4.nd with nonces := n1.nonces } := by
                  unfold nd.Nd.draw_nonce at hdn
                  obtain ⟨⟨_, _⟩, _, hdn⟩ := Library.bind_ok_inv hdn; simp only [Std.uncurry_apply_pair] at hdn
                  obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdn; rfl
                have hks := LinkEffect.schedule_keeps_parts Effect.Places.placesMem hsch
                obtain ⟨hdue_le, hdue_at⟩ := places_schedule_due_le hsch
                have hat_val := places_active_at_val hat_
                have hx4n : ExtraSettleInv { s4 with medium := m1, nd := n1 } := by
                  rw [hnd_eq]; exact extraSettleInv_copy hx4 (h11 := hm1_eq) (h14 := hx4.now_lt_max)
                refine ⟨extraSettleInv_copy hx4n
                  hks.nd_enabled hks.nd_solicit_at hks.nd_dad_transmits hks.neighbours
                  hks.neighbour_hint hks.nd_cache hks.nd_own hks.nd_own_len hks.nd_retrans_ms
                  hks.nd_reachable_ms hks.medium (by rw [hks.now]) hdue_le (hks.now ▸ hx4.now_lt_max)
                  hks.addresses_len (by rw [hks.arp_due]),
                  hks.medium.trans hm1_eq, fun _ => ?_⟩
                refine ⟨by simp [LinkEffect.no_own_eq], by simp [LinkEffect.no_own_eq], ?_, hdue_at⟩
                have hs6now : s6'.now = s1.now := hks.now.trans (hnow4.trans h3.2.2)
                rw [hs6now]; dsimp only; omega
              · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnew
                exact ⟨extraSettleInv_copy hx4 (h11 := hm1_eq) (h14 := hx4.now_lt_max), hm1_eq, fun hst => by cases hst⟩
            obtain ⟨⟨os, assigned⟩, hos, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
            have hos_eq : os = own.state ∧ (assigned = true ↔ own.state = .Assigned) := by
              cases hs : own.state <;> rw [hs] at hos <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hos <;> simp
            obtain ⟨⟨_, back⟩, hmut, hreq⟩ := Library.bind_ok_inv hreq
            change Array.Insts.CoreConvertAsMutSlice.as_mut s6.nd.own = ok _ at hmut
            rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
            simp only [Std.uncurry_apply_pair] at hreq
            obtain ⟨⟨_, put⟩, himut, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
            obtain ⟨i1, hi1, hreq⟩ := Library.bind_ok_inv hreq
            simp only [lift, Std.bind_ok] at hreq
            have hlt := slice_index_mut_lt himut
            have hlt8 : s6.nd.own_len.val < 8 := by
              rw [Slice.length, Array.val_to_slice, s6.nd.own.property] at hlt; scalar_tac
            obtain ⟨⟨_, put'⟩, him', _, hput'v⟩ :=
              LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s6.nd.own.to_slice s6.nd.own_len hlt)
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans him')
            have hi1v := Library.add_val hi1; have hone : (1#usize).val = 1 := rfl
            have hown_same : { own with state := os } = own := by rw [hos_eq.1]
            rw [hown_same] at hreq
            have hback : (LinkLayerState.arrayMutBack s6.nd.own (put own)).val =
                s6.nd.own.val.set s6.nd.own_len.val own := by
              have hp : (put own).val = s6.nd.own.val.set s6.nd.own_len.val own := by
                rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
              rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hp, List.length_set]; exact s6.nd.own.property), hp]
            cases hass : assigned with
            | true =>
              rw [hass] at hreq; simp only [↓reduceIte] at hreq
              have hown_ass : own.state = .Assigned := hos_eq.2.mp hass
              obtain ⟨due', hdue', hreq⟩ := Library.bind_ok_inv hreq
              obtain ⟨⟨_, s7⟩, howe, hreq⟩ := Library.bind_ok_inv hreq; simp only [Std.uncurry_apply_pair] at hreq
              obtain rfl := Library.ok_inj hreq
              have hdue_case : (eth = true ∧ due' = 0#u64) ∨ (eth = false ∧ due' = s6.due ∧ s6.medium = .Ip) := by
                cases heth : eth with
                | true =>
                  rw [heth] at hdue'; simp only [↓reduceIte] at hdue'
                  exact Or.inl ⟨rfl, (Library.ok_inj hdue').symm⟩
                | false =>
                  rw [heth] at hdue'; simp only [Bool.false_eq_true, ↓reduceIte] at hdue'
                  have hip : s6.medium = .Ip := by
                    rw [hnew_ok.2.1]
                    cases hm : s4.medium with
                    | Ethernet => exact absurd (hme_eq.2.mpr hm) (by rw [heth]; decide)
                    | Ip => rfl
                  exact Or.inr ⟨rfl, (Library.ok_inj hdue').symm, hip⟩
              have hmid : ExtraSettleInv { s6 with
                  nd := { s6.nd with
                          own := LinkLayerState.arrayMutBack s6.nd.own (put own),
                          own_len := i1, generation := core.num.U64.wrapping_add s6.nd.generation 1#u64 },
                  due := due' } :=
                { hnew_ok.1 with
                  own_dad_inv := by
                    intro j hj o hget hst; dsimp only at hj; rw [hback] at hget
                    by_cases hja : j = s6.nd.own_len.val
                    · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
                      obtain rfl := Option.some.inj hget; rw [hown_ass] at hst; cases hst
                    · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                      exact hnew_ok.1.own_dad_inv j (by omega) o hget hst
                  own_dad_zero_deadline := by
                    intro j hj o hget hst hz; dsimp only at hj; rw [hback] at hget
                    by_cases hja : j = s6.nd.own_len.val
                    · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
                      obtain rfl := Option.some.inj hget; rw [hown_ass] at hst; cases hst
                    · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                      exact hnew_ok.1.own_dad_zero_deadline j (by omega) o hget hst hz
                  due_le_dad := by
                    intro j hj o hget hst; dsimp only at hj; rw [hback] at hget
                    by_cases hja : j = s6.nd.own_len.val
                    · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
                      obtain rfl := Option.some.inj hget; rw [hown_ass] at hst; cases hst
                    · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                      rcases hdue_case with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
                      · exact Nat.zero_le _
                      · exact hnew_ok.1.due_le_dad j (by omega) o hget hst
                  due_le_cache := by
                    intro j hj n hget hne
                    rcases hdue_case with ⟨_, rfl⟩ | ⟨_, rfl, hip⟩
                    · exact Nat.zero_le _
                    · exact absurd (hnew_ok.1.ip_cache_empty hip j hj n hget) hne
                  due_le_ns := by
                    intro _ j hj n hget hne _
                    rcases hdue_case with ⟨_, rfl⟩ | ⟨_, _, hip⟩
                    · exact ⟨fun _ => rfl, fun _ _ => Nat.zero_le _⟩
                    · exact absurd (hnew_ok.1.ip_cache_empty hip j hj n hget) hne
                  due_le_ns_tentative := by
                    intro _ _ j hj n hget hne _
                    rcases hdue_case with ⟨_, rfl⟩ | ⟨_, _, hip⟩
                    · exact Nat.zero_le _
                    · exact absurd (hnew_ok.1.ip_cache_empty hip j hj n hget) hne }
              cases (LinkEffect.queue_up_effect Effect.Places.placesMem _ _ _ _ _).mp
                ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe) <;>
                exact extraSettleInv_copy hmid (h14 := hmid.now_lt_max)
            | false =>
              rw [hass] at hreq; simp only [Bool.false_eq_true, ↓reduceIte] at hreq
              obtain rfl := Library.ok_inj hreq
              have hown_tent : own.state = .Tentative := by
                cases hs : own.state with
                | Tentative => rfl
                | Assigned => exact absurd (hos_eq.2.mpr hs) (by rw [hass]; decide)
                | Duplicate =>
                  unfold discovery.Link.new_own at hnew
                  obtain ⟨⟨_, _⟩, _, hnew⟩ := Library.bind_ok_inv hnew; simp only [Std.uncurry_apply_pair] at hnew
                  obtain ⟨_, _, hnew⟩ := Library.bind_ok_inv hnew
                  split at hnew
                  · obtain ⟨_, _, hnew⟩ := Library.bind_ok_inv hnew
                    obtain ⟨⟨_, _⟩, _, hnew⟩ := Library.bind_ok_inv hnew; simp only [Std.uncurry_apply_pair] at hnew
                    obtain ⟨_, _, hnew⟩ := Library.bind_ok_inv hnew
                    obtain ⟨rfl, _⟩ := Library.ok_pair_inj hnew; cases hs
                  · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hnew; cases hs
              obtain ⟨href, hs0, hdl_now, hdue_own⟩ := hnew_ok.2.2 hown_tent
              exact { hnew_ok.1 with
                own_dad_inv := by
                  intro j hj o hget hst; dsimp only at hj; rw [hback] at hget
                  by_cases hja : j = s6.nd.own_len.val
                  · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
                    obtain rfl := Option.some.inj hget
                    exact ⟨href, by rw [hs0]; scalar_tac, fun hpos => by rw [hs0] at hpos; exact absurd hpos (by decide)⟩
                  · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                    exact hnew_ok.1.own_dad_inv j (by omega) o hget hst
                own_dad_zero_deadline := by
                  intro j hj o hget hst hz; dsimp only at hj; rw [hback] at hget
                  by_cases hja : j = s6.nd.own_len.val
                  · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
                    obtain rfl := Option.some.inj hget; exact hdl_now
                  · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                    exact hnew_ok.1.own_dad_zero_deadline j (by omega) o hget hst hz
                due_le_dad := by
                  intro j hj o hget hst; dsimp only at hj; rw [hback] at hget
                  by_cases hja : j = s6.nd.own_len.val
                  · subst hja; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)] at hget
                    obtain rfl := Option.some.inj hget; exact hdue_own
                  · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                    exact hnew_ok.1.due_le_dad j (by omega) o hget hst
                due_le_ns := by
                  intro ⟨src, hsrc, hsrc_or⟩
                  have htent_true := places_has_tentative_of_mem
                    (n := { s6.nd with
                            own := LinkLayerState.arrayMutBack s6.nd.own (put own),
                            own_len := i1, generation := core.num.U64.wrapping_add s6.nd.generation 1#u64 })
                    (idx := s6.nd.own_len.val) (o := own) (by dsimp only; omega) (by dsimp only; omega)
                    (by dsimp only; rw [hback, List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)])
                    hown_tent
                  have hne0 : src ≠ 0#u128 := by
                    rcases hsrc_or with h | htf
                    · exact h
                    · cases Library.ok_inj (htent_true.symm.trans htf)
                  have hsame_src := places_assigned_source_append_tentative (n1 := s6.nd)
                    (n2 := { s6.nd with
                             own := LinkLayerState.arrayMutBack s6.nd.own (put own),
                             own_len := i1, generation := core.num.U64.wrapping_add s6.nd.generation 1#u64 })
                    hlt8 (by dsimp only; omega)
                    (fun j hj => by dsimp only; rw [hback, List.getElem?_set_ne (by omega)])
                    (by dsimp only; rw [hback, List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)])
                    hown_tent
                  rw [hsame_src] at hsrc
                  exact hnew_ok.1.due_le_ns ⟨src, hsrc, Or.inl hne0⟩
                due_le_ns_tentative := by
                  intro hasrc _ j hj n hget hne hw
                  have hsame_src := places_assigned_source_append_tentative (n1 := s6.nd)
                    (n2 := { s6.nd with
                             own := LinkLayerState.arrayMutBack s6.nd.own (put own),
                             own_len := i1, generation := core.num.U64.wrapping_add s6.nd.generation 1#u64 })
                    hlt8 (by dsimp only; omega)
                    (fun k hk => by dsimp only; rw [hback, List.getElem?_set_ne (by omega)])
                    (by dsimp only; rw [hback, List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hlt)])
                    hown_tent
                  rw [hsame_src] at hasrc
                  obtain ⟨b, hb⟩ := places_nd_has_tentative_ok s6.nd (by omega)
                  cases b with
                  | true =>
                    exact hnew_ok.1.due_le_ns_tentative hasrc hb j hj n hget hne hw
                  | false =>
                    obtain ⟨hnev, hat⟩ := hnew_ok.1.due_le_ns ⟨0#u128, hasrc, Or.inr hb⟩ j hj n hget hne hw
                    cases hsp : n.ns_spaced_from with
                    | Never =>
                      rw [hnev hsp]; exact Nat.zero_le _
                    | At f =>
                      have hle := hat f hsp
                      dsimp only [LinkLayerState.activeAt, LinkLayerState.unsendableTentativeAt,
                        LinkLayerState.whenReadyAt]
                      rw [hsp]
                      dsimp only [LinkLayerState.whenReady]
                      omega }

/-- `Used::unanswered` preserves `ExtraSettleInv` on `self.link`. -/
theorem places_used_unanswered_extra_inv {D : Type _} {self after : interface.Used D} {now : U64}
    {o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason)}
    (hinv : PlacesLinkInv self.link) (hextra : ExtraSettleInv self.link)
    (h : interface.Used.unanswered self now = ok (o, after)) :
    ExtraSettleInv after.link := by
  have hloop : ∀ u : interface.Used D,
      _root_.Counted.OkThen (interface.Used.unanswered_loop now u)
        (fun r => PlacesLinkInv u.link → ExtraSettleInv u.link → ExtraSettleInv r.2.2.1) := by
    apply interface.Used.unanswered_loop.fixpoint_induct
      (motive := fun f => ∀ u : interface.Used D,
        _root_.Counted.OkThen (f u) (fun r => PlacesLinkInv u.link → ExtraSettleInv u.link → ExtraSettleInv r.2.2.1))
    · apply Lean.Order.admissible_pi; intro; apply _root_.Counted.okThen_func_admissible
    · intro _ ih u
      rw [_root_.Counted.okThen_iff]
      intro r hrun hi hx
      dsimp only at hrun
      obtain ⟨⟨p, l⟩, hp, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      have hi1 := places_pull_inv_full hi hp
      have hx1 := places_pull_extra_inv hi hx hp
      cases p with
      | Taken | Nothing => dsimp only at hrun; obtain rfl := Library.ok_inj hrun; exact hx1
      | Up report =>
        dsimp only at hrun
        cases report with
        | Unreachable _ => dsimp only at hrun; obtain rfl := Library.ok_inj hrun; exact hx1
        | Packet _ | Address _ | Parameters _ =>
          dsimp only at hrun
          exact ((_root_.Counted.okThen_iff _ _).mp (ih { u with link := l })) r hrun hi1 hx1
  unfold interface.Used.unanswered at h
  obtain ⟨r, hlr, hok⟩ := Library.bind_ok_inv h
  have hx := ((_root_.Counted.okThen_iff _ _).mp (hloop self)) r hlr hinv hextra
  rcases r with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok; exact hx

/-- `Used::set_ip_addrs` preserves `ExtraSettleInv` on `self.link`. -/
theorem places_used_set_ip_addrs_extra_inv {D : Type _} {self after : interface.Used D} {now : U64}
    {cidrs : Slice fictionet_core.addresses.Cidr} {ok_ : Bool}
    (hinv : PlacesLinkInv self.link) (hextra : ExtraSettleInv self.link)
    (h : interface.Used.set_ip_addrs self now cidrs = ok (ok_, after)) :
    ExtraSettleInv after.link := by
  have hwd : ∀ (u u' : interface.Used D) a, PlacesLinkInv u.link → ExtraSettleInv u.link →
      interface.Used.withdraw u now a = ok u' → PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link := by
    intro u u' a hi hx hrun
    unfold interface.Used.withdraw at hrun
    obtain ⟨call, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨⟨ans, l⟩, hc, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    obtain rfl := Library.ok_inj hrun
    exact ⟨places_call_inv_local hi hc, places_call_extra_inv hi hx hc⟩
  have hins : ∀ (u u' : interface.Used D) a b, PlacesLinkInv u.link → ExtraSettleInv u.link →
      interface.Used.install u now a b = ok u' → PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link := by
    intro u u' a b hi hx hrun
    unfold interface.Used.install at hrun
    obtain ⟨call, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨⟨ans, l⟩, hc, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
    obtain rfl := Library.ok_inj hrun
    exact ⟨places_call_inv_local hi hc, places_call_extra_inv hi hx hc⟩
  have hrep0 : ∀ (old new : Slice fictionet_core.addresses.Cidr) (u : interface.Used D) (at_ : Usize),
      _root_.Counted.OkThen (interface.Used.replace_loop0 u now old new at_)
        (fun u' => PlacesLinkInv u.link → ExtraSettleInv u.link → PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link) := by
    intro old new
    apply interface.Used.replace_loop0.fixpoint_induct
      (motive := fun f => ∀ (u : interface.Used D) (at_ : Usize),
        _root_.Counted.OkThen (f u at_) (fun u' => PlacesLinkInv u.link → ExtraSettleInv u.link → PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply _root_.Counted.okThen_func_admissible
    · intro _ ih u at_
      rw [_root_.Counted.okThen_iff]
      intro u' hrun hi hx; dsimp only at hrun
      split at hrun
      · obtain ⟨gc, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨addr, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u1, hu1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u2, hu2, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        have h1 : PlacesLinkInv u1.link ∧ ExtraSettleInv u1.link := by
          split at hu1
          · obtain rfl := Library.ok_inj hu1; exact ⟨hi, hx⟩
          · exact hwd u u1 addr hi hx hu1
        have h2 : PlacesLinkInv u2.link ∧ ExtraSettleInv u2.link := by
          cases o with
          | none => dsimp only at hu2; obtain rfl := Library.ok_inj hu2; exact h1
          | some anycast =>
            dsimp only at hu2
            obtain ⟨_, _, hu2⟩ := Library.bind_ok_inv hu2
            split at hu2
            · obtain rfl := Library.ok_inj hu2; exact h1
            · obtain ⟨_, _, hu2⟩ := Library.bind_ok_inv hu2
              split at hu2
              · obtain rfl := Library.ok_inj hu2; exact h1
              · exact hwd u1 u2 anycast h1.1 h1.2 hu2
        exact ((_root_.Counted.okThen_iff _ _).mp (ih u2 at1)) u' hrun h2.1 h2.2
      · obtain rfl := Library.ok_inj hrun; exact ⟨hi, hx⟩
  have hrep1 : ∀ (old new : Slice fictionet_core.addresses.Cidr) (u : interface.Used D) (at_ : Usize),
      _root_.Counted.OkThen (interface.Used.replace_loop1 u now old new at_)
        (fun u' => PlacesLinkInv u.link → ExtraSettleInv u.link → PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link) := by
    intro old new
    apply interface.Used.replace_loop1.fixpoint_induct
      (motive := fun f => ∀ (u : interface.Used D) (at_ : Usize),
        _root_.Counted.OkThen (f u at_) (fun u' => PlacesLinkInv u.link → ExtraSettleInv u.link → PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply _root_.Counted.okThen_func_admissible
    · intro _ ih u at_
      rw [_root_.Counted.okThen_iff]
      intro u' hrun hi hx; dsimp only at hrun
      split at hrun
      · obtain ⟨gc, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨addr, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u1, hu1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u2, hu2, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        have h1 : PlacesLinkInv u1.link ∧ ExtraSettleInv u1.link := by
          split at hu1
          · exact hins u u1 addr false hi hx hu1
          · obtain rfl := Library.ok_inj hu1; exact ⟨hi, hx⟩
        have h2 : PlacesLinkInv u2.link ∧ ExtraSettleInv u2.link := by
          cases o with
          | none => dsimp only at hu2; obtain rfl := Library.ok_inj hu2; exact h1
          | some anycast =>
            dsimp only at hu2
            obtain ⟨_, _, hu2⟩ := Library.bind_ok_inv hu2
            split at hu2
            · obtain rfl := Library.ok_inj hu2; exact h1
            · exact hins u1 u2 anycast true h1.1 h1.2 hu2
        exact ((_root_.Counted.okThen_iff _ _).mp (ih u2 at1)) u' hrun h2.1 h2.2
      · obtain rfl := Library.ok_inj hrun; exact ⟨hi, hx⟩
  unfold interface.Used.set_ip_addrs at h
  obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
  cases o with
  | none => dsimp only at h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hextra
  | some _ =>
    dsimp only at h
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hextra
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨u1, hrep, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, hbcast, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
        have hu1 : PlacesLinkInv u1.link ∧ ExtraSettleInv u1.link := by
          unfold interface.Used.replace at hrep
          obtain ⟨old, _, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨new, _, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨r1, hr1, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨r2, hr2, hrep⟩ := Library.bind_ok_inv hrep
          obtain rfl := Library.ok_inj hrep
          have h1 := ((_root_.Counted.okThen_iff _ _).mp (hrep0 old new self 0#usize)) r1 hr1 hinv hextra
          exact ((_root_.Counted.okThen_iff _ _).mp (hrep1 old new r1 0#usize)) r2 hr2 h1.1 h1.2
        unfold interface.Used.answer_broadcasts at hbcast
        obtain ⟨⟨_, _⟩, _, hbcast⟩ := Library.bind_ok_inv hbcast; simp only [Std.uncurry_apply_pair] at hbcast
        obtain ⟨_, _, hbcast⟩ := Library.bind_ok_inv hbcast
        obtain ⟨_, hl', hbcast⟩ := Library.bind_ok_inv hbcast
        obtain rfl := Library.ok_inj hbcast
        exact places_set_ipv4_broadcasts_extra_inv hu1.2 hl'
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hextra

/-- `Port::new` establishes `ExtraSettleInv` on every constructed port's link. -/
theorem places_port_new_extra_inv {D : Type _} (driver : fictionet_stack.device.Device D) (device : D)
    (hw : fictionet_net.address.HardwareAddress) (secrets : interface.LinkSecrets)
    (ip_addrs : Slice fictionet_core.addresses.Cidr) {port : interface.Port D}
    (h : interface.Port.new driver device hw secrets ip_addrs = ok (.Ok port)) :
    ∃ used, port.used = some used ∧ ExtraSettleInv used.link := by
  have hbody : ∀ (caps : fictionet_stack.device.DeviceCapabilities) (m : Medium) (a : Std.Array U8 6#usize),
      (do
        let b ← station_allowed m a
        if b = true then do
          let device_mtu ← caps.ip_mtu
          let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from device_mtu
          match r with
          | core.result.Result.Ok mtu =>
            let c ← places.CONFIG
            let a1 ← memory.ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.router
            let s ← interface.LinkSecrets.into_sources secrets
            let link ← Link.new Effect.Places.placesMem c a1 m a s mtu
            match link with
            | none => ok (core.result.Result.Err Error.Device)
            | some link1 => do
              let l ← fictionet_layer_ip.icmp.Limit.new
              let (b1, used) ← interface.Used.set_ip_addrs
                { device := device, link := link1, device_mtu, own := fictionet_layer_ip.given.GivenAddrs.NONE,
                  limit := l, counts := Counts.NONE, waiting := 0#usize, wake := core.num.U64.MAX,
                  is_blocked := false, has_more := false } 0#u64 ip_addrs
              if b1 = true then ok (core.result.Result.Ok ({ used := some used } : interface.Port D))
              else ok (core.result.Result.Err Error.Address)
          | core.result.Result.Err _ => ok (core.result.Result.Err Error.Device)
        else ok (core.result.Result.Err Error.HardwareAddress)) = ok (.Ok port) →
      ∃ used, port.used = some used ∧ ExtraSettleInv used.link := by
    intro caps m a hb
    obtain ⟨_, _, hb⟩ := Library.bind_ok_inv hb
    split at hb
    · obtain ⟨_, _, hb⟩ := Library.bind_ok_inv hb
      obtain ⟨r, _, hb⟩ := Library.bind_ok_inv hb
      cases r with
      | Err _ => cases Library.ok_inj hb
      | Ok mtu =>
        obtain ⟨_, hcfg, hb⟩ := Library.bind_ok_inv hb
        rw [Effect.Places.places_config_ok] at hcfg; obtain rfl := Library.ok_inj hcfg
        obtain ⟨arenas, _, hb⟩ := Library.bind_ok_inv hb
        obtain ⟨s, _, hb⟩ := Library.bind_ok_inv hb
        obtain ⟨made, hmade, hb⟩ := Library.bind_ok_inv hb
        cases made with
        | none => dsimp only at hb; cases Library.ok_inj hb
        | some link1 =>
          dsimp only at hb
          have hi1 := (Effect.Interface.places_link_new_inv arenas _ _ s mtu hmade).1
          have hx1 := places_link_new_extra_inv arenas _ _ s mtu hmade
          obtain ⟨_, _, hb⟩ := Library.bind_ok_inv hb
          obtain ⟨⟨_, used⟩, hset, hb⟩ := Library.bind_ok_inv hb; simp only [Std.uncurry_apply_pair] at hb
          split at hb
          · cases Library.ok_inj hb
            exact ⟨used, rfl, places_used_set_ip_addrs_extra_inv hi1 hx1 hset⟩
          · cases Library.ok_inj hb
    · cases Library.ok_inj hb
  unfold interface.Port.new at h
  obtain ⟨caps, _, h⟩ := Library.bind_ok_inv h
  cases hcm : caps.medium with
  | Ethernet =>
    rw [hcm] at h; dsimp only at h
    cases hw with
    | Ip => dsimp only at h; cases Library.ok_inj h
    | Ethernet a => dsimp only at h; exact hbody caps .Ethernet a h
  | Ip =>
    rw [hcm] at h; dsimp only at h
    cases hw with
    | Ip => dsimp only at h; exact hbody caps .Ip (Array.repeat 6#usize 0#u8) h
    | Ethernet _ => dsimp only at h; cases Library.ok_inj h

end RouterProofs.Top
