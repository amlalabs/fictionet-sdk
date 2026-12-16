import LinkLayer.Lemmas.BareIp.FrameTactic
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.BareIp.Obligations
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.NudStep

/-! # Bare IP (`Medium::Ip`) refinement of `Link<Arrays>` against `Link.Calls.rfc` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerBareIp

private theorem bare_withdraw_own_loop_spec (own_len : Usize) (hlen : own_len.val ≤ 4) :
    ∀ (k : Nat) (arr : Std.Array nd.Own 4#usize) (at' : Usize),
      at'.val < own_len.val → own_len.val - 1 - at'.val = k →
      ∃ arr', discovery.Link.withdraw_own_loop Mem arr own_len at' = ok arr' ∧
        arr'.val.take (own_len.val - 1) =
          arr.val.take at'.val ++ (arr.val.drop (at'.val + 1)).take (own_len.val - 1 - at'.val) := by
  intro k; induction k with
  | zero =>
    intro arr at' hat hm
    obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
    have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
    have h1 : at'.val = own_len.val - 1 := by omega
    refine ⟨arr, ?_, by rw [h1, Nat.sub_self]; simp⟩
    rw [discovery.Link.withdraw_own_loop, ha1, Std.bind_ok, ite_eq_right (fun h => by have : a1.val < own_len.val := h; omega)]
  | succ k ih =>
    intro arr at' hat hm
    obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
    have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
    have hlt1 : a1 < own_len := show a1.val < own_len.val by omega
    have hat4 : at'.val < 4 := by omega
    have ha14 : a1.val < 4 := by omega
    have harr4 : arr.val.length = 4 := arr.property
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec arr.to_slice a1 (by simp [Slice.length, Array.val_to_slice, harr4]; exact ha14))
    obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec arr.to_slice at' v (by simp [Slice.length, Array.val_to_slice, harr4]; exact hat4))
    let arr1 : Std.Array nd.Own 4#usize := arrayMutBack arr sl1
    have harr1_val : arr1.val = arr.val.set at'.val (arr.val[at'.val + 1]'(by omega)) := by
      have hb : sl1.val = arr.val.set at'.val v := by rw [hsl1v, slice_set_val, Array.val_to_slice]
      have hve : v = arr.val[at'.val + 1]'(by omega) := by
        simp only [Array.val_to_slice] at hvv; rw [hvv]; congr 1
      rw [hve] at hb
      exact (arrayMutBack_val arr sl1 (by rw [hb, List.length_set, harr4]; rfl)).trans hb
    obtain ⟨arr', harr', harr'_take⟩ := ih arr1 a1 (by omega) (by omega)
    refine ⟨arr', ?_, ?_⟩
    · rw [discovery.Link.withdraw_own_loop, ha1, Std.bind_ok, ite_eq_left hlt1,
        bare_own_ref, Std.bind_ok, hv, Std.bind_ok, bare_own_mut, Std.bind_ok]
      simp only [uncurry_apply_pair]
      rw [hsl1, Std.bind_ok]
      exact harr'
    · rw [harr'_take, harr1_val, ha1e]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop, harr4]; omega
      · intro j hj1 hj2
        have hlen_l : ((arr.val.set at'.val (arr.val[at'.val + 1]'(by omega))).take (at'.val + 1)).length = at'.val + 1 := by
          rw [List.length_take, List.length_set, harr4]; omega
        by_cases hjlt : j < at'.val
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp [List.length_take, harr4]; omega)]
          simp [List.getElem_take, List.getElem_set_ne (Ne.symm (Nat.ne_of_lt hjlt))]
        · by_cases hjeq : j = at'.val
          · subst hjeq
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by simp [List.length_take, harr4])]
            simp [List.getElem_take, List.getElem_set_self, List.length_take, harr4, Nat.min_eq_left (Nat.le_of_lt hat4)]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [List.length_take, harr4]; omega)]
            simp [List.getElem_take, List.getElem_drop, List.length_take, List.length_set, harr4,
              Nat.min_eq_left (Nat.le_of_lt hat4), Nat.min_eq_left (show at'.val + 1 ≤ 4 by omega)]
            rw [List.getElem_set_ne (by omega)]
            congr 1; omega

private theorem bare_own_filter_map (xs : List nd.Own) (addr : U128) :
    (xs.map fun o => (⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩ : _root_.Link.Nd.Host.OwnAddress)).filter
      (fun o => o.address != ip6Of addr) =
    (xs.filter (fun o => o.address != addr)).map
      fun o => ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hx : x.address = addr
    · subst hx; simp [ih]
    · have hne : ip6Of x.address ≠ ip6Of addr := fun h => hx (ip6Of_inj h)
      simp [bne_iff_ne, hx, hne, ih]

private theorem bare_withdraw_own_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) (addr : U128) :
    ∃ s', discovery.Link.withdraw_own Mem s addr = ok s' ∧
      s' = { s with nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }, due := core.num.U64.MAX } ∧
      s'.nd.own_len.val ≤ s.nd.own_len.val ∧
      s'.nd.own.val.take s'.nd.own_len.val =
        (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) ∧
      BareIpInv c s' { q with nd := { q.nd with own := q.nd.own.filter (fun o => o.address != ip6Of addr) } } := by
  obtain ⟨pl, own_place_post⟩ := LinkLayerNdCore.own_place_spec s.nd addr inv.own_len_le
  have hpl := own_place_post.run
  have hple := own_place_post.le
  have hprev_ne := own_place_post.before
  have hplt := own_place_post.found
  unfold discovery.Link.withdraw_own
  rw [hpl, Std.bind_ok]
  by_cases heq : pl = s.nd.own_len
  · rw [ite_eq_left heq]
    have hnmem : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ addr := by
      intro o ho; obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
      have hj_lt : j < s.nd.own_len.val := by rw [List.length_take, s.nd.own.property] at hj; omega
      have h1 := List.getElem?_eq_getElem hj; rw [List.getElem?_take_of_lt hj_lt, hget] at h1
      intro ha; exact hprev_ne j (by rw [heq]; exact hj_lt) (by simp [h1, ha])
    have hflt_s : (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) =
        s.nd.own.val.take s.nd.own_len.val := by
      rw [List.filter_eq_self]; intro o ho; simp [bne_iff_ne, hnmem o ho]
    have hflt_q : q.nd.own.filter (fun o => o.address != ip6Of addr) = q.nd.own := by
      rw [List.filter_eq_self]; intro o ho; rw [inv.own_eq, List.mem_map] at ho
      obtain ⟨x, hx, rfl⟩ := ho; simp [bne_iff_ne]; intro heq'; exact hnmem x hx (ip6Of_inj heq')
    have hs_due : { s with nd := { s.nd with own := s.nd.own, own_len := s.nd.own_len, generation := s.nd.generation }, due := core.num.U64.MAX } = s := by
      have hd := inv.due_max; cases s with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ => cases nd0; simp only at hd; subst hd; rfl
    exact ⟨s, rfl, hs_due.symm, le_refl _, hflt_s.symm, by
      have hqe : { q with nd := { q.nd with own := q.nd.own.filter (fun o => o.address != ip6Of addr) } } = q := by
        rw [hflt_q]
      rw [hqe]; exact inv⟩
  · rw [ite_eq_right heq]
    have hplt_v : pl.val < s.nd.own_len.val := by have : pl.val ≠ s.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
    obtain ⟨op, hop_get, hop_addr⟩ := hplt hplt_v
    obtain ⟨arr', harr', harr'_take⟩ :=
      bare_withdraw_own_loop_spec s.nd.own_len inv.own_len_le (s.nd.own_len.val - 1 - pl.val) s.nd.own pl hplt_v rfl
    obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s.nd.own_len) (y := 1#usize) (by scalar_tac))
    have hl1e : l1.val = s.nd.own_len.val - 1 := by have : (1#usize).val = 1 := rfl; omega
    have harr'4 : arr'.val.length = 4 := arr'.property
    obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec arr'.to_slice l1 nd.NO_OWN (by simp [Slice.length, Array.val_to_slice, harr'4]; have := inv.own_len_le; omega))
    let arr2 : Std.Array nd.Own 4#usize := arrayMutBack arr' sl2
    have harr2_val : arr2.val = arr'.val.set l1.val nd.NO_OWN := by
      have hb : sl2.val = arr'.val.set l1.val nd.NO_OWN := by rw [hsl2v, slice_set_val, Array.val_to_slice]
      exact (arrayMutBack_val arr' sl2 (by rw [hb, List.length_set, harr'4]; rfl)).trans hb
    have hsown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have htake2 : arr2.val.take l1.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) := by
      have htake_a : arr2.val.take l1.val = arr'.val.take (s.nd.own_len.val - 1) := by
        rw [harr2_val, hl1e]
        apply List.ext_getElem (by simp [List.length_take, harr'4])
        intro j hj1 hj2
        have hj_lt : j < s.nd.own_len.val - 1 := by simp [List.length_take, harr'4] at hj1; omega
        simp [List.getElem_take, List.getElem_set_ne (Nat.ne_of_gt hj_lt)]
      rw [htake_a, harr'_take]
      have hsplit : s.nd.own.val.take s.nd.own_len.val =
          s.nd.own.val.take pl.val ++ op :: (s.nd.own.val.drop (pl.val + 1)).take (s.nd.own_len.val - 1 - pl.val) := by
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop, hsown4]; have := inv.own_len_le; omega
        · intro j hj1 hj2
          have hp_len : (s.nd.own.val.take pl.val).length = pl.val := by
            rw [List.length_take, hsown4]; have := inv.own_len_le; omega
          by_cases hjlt : j < pl.val
          · rw [List.getElem_append_left (by omega)]; simp [List.getElem_take]
          · by_cases hjeq : j = pl.val
            · subst hjeq; rw [List.getElem_append_right (by omega)]; simp [hp_len, List.getElem_take]
              have h1 := List.getElem?_eq_getElem (show pl.val < s.nd.own.val.length by rw [hsown4]; have := inv.own_len_le; omega)
              rw [hop_get] at h1; exact (Option.some.inj h1).symm
            · rw [List.getElem_append_right (by omega)]
              have hjgt : pl.val < j := by omega
              have hdiff_pos : 0 < j - (s.nd.own.val.take pl.val).length := by omega
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdiff_pos)
              simp only [hm, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
              congr 1; omega
      have hnd := inv.own_nodup
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
      rw [hsplit, List.filter_append, List.filter_cons, hop_addr, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf1 : (s.nd.own.val.take pl.val).filter (fun o => o.address != addr) = s.nd.own.val.take pl.val := by
        rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
        intro heq'; have heq'' : x.address = addr := UScalar.eq_of_val_eq heq'
        exact hnd.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self ..) (heq''.trans hop_addr.symm)
      have hf2 : ((s.nd.own.val.drop (pl.val + 1)).take (s.nd.own_len.val - 1 - pl.val)).filter (fun o => o.address != addr) =
          (s.nd.own.val.drop (pl.val + 1)).take (s.nd.own_len.val - 1 - pl.val) := by
        rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
        intro heq'; have heq'' : x.address = addr := UScalar.eq_of_val_eq heq'
        exact hnd.2.1.1 (by rw [hop_addr, ← heq'']; exact List.mem_map_of_mem hx)
      rw [hf1, hf2]
    let s_mid : ArrayLink :=
      { s with nd := { s.nd with own := arr2, own_len := l1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 }, due := core.num.U64.MAX }
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with own := q.nd.own.filter (fun o => o.address != ip6Of addr) } }
    have hmap_flt : (arr2.val.take l1.val).map (·.address) =
        ((s.nd.own.val.take s.nd.own_len.val).map (·.address)).filter (· != addr) := by
      rw [htake2, List.filter_map]; rfl
    have inv_mid : BareIpInv c s_mid q' :=
      (LinkBareIpFrame.inv_frame inv [.due, .ndOwn, .ndOwnLen, .ndGeneration] [.ndOwn]
        (by frame_same [hsown4])
        (by frame_same)
        (by
          bare_frame_rest
          case ownLenLe =>
            change l1.val ≤ 4; have := inv.own_len_le; omega
          case ownNodup =>
            change ((arr2.val.take l1.val).map (·.address)).Nodup
            rw [hmap_flt]; exact inv.own_nodup.filter _
          case ownAssigned =>
            intro i hi o ho
            have hmem : o ∈ arr2.val.take l1.val := by
              have h1 : (arr2.val.take l1.val)[i]? = some o := by rw [List.getElem?_take_of_lt hi]; exact ho
              exact List.mem_of_getElem? h1
            rw [htake2] at hmem
            have hmem0 := (List.mem_filter.mp hmem).1
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem0
            have hj_lt : j < s.nd.own_len.val := by rw [List.length_take, hsown4] at hj; omega
            have h1 := List.getElem?_eq_getElem hj; rw [List.getElem?_take_of_lt hj_lt, hget] at h1
            exact inv.own_assigned j hj_lt o h1
          case ownEq =>
            change q.nd.own.filter (fun o => o.address != ip6Of addr) = (arr2.val.take l1.val).map _
            rw [htake2, inv.own_eq]
            exact bare_own_filter_map _ addr))
    have hnd_max := bare_next_due_max inv_mid
    refine ⟨s_mid, ?_, rfl, by change l1.val ≤ s.nd.own_len.val; omega, htake2, inv_mid⟩
    rw [harr', Std.bind_ok, hl1, Std.bind_ok, bare_own_mut, Std.bind_ok]
    simp only [uncurry_apply_pair]
    rw [hsl2, Std.bind_ok, lift, Std.bind_ok]
    have hs_mid_eq : ({ s with nd := { s.nd with own := arr2, own_len := l1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } } : ArrayLink) = s_mid := by
      have hd := inv.due_max; dsimp only [s_mid]; cases s; simp only at hd; subst hd; rfl
    rw [hs_mid_eq, hnd_max, Std.bind_ok]

private theorem bare_request_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reps q',
      discovery.Link.request Mem s s.now rq = ok s' ∧
      _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest rq) own' reps) q' ∧
      BareIpInv c s' q' := by
  have hmiss : _root_.Link.Calls.missedAt c q.nd s.now.val false := by
    simp [_root_.Link.Calls.missedAt, inv.nd_not_missed, bare_not_overdue inv s.now.val]
  have hqat : q.at s.now.val = q := LinkLayerNdWire.state_at_self inv.clock_eq
  cases rq with
  | Withdraw addr =>
    unfold discovery.Link.request discovery.Link.withdraw; dsimp only
    rw [bare_drop_owed_na_noop inv addr, Std.bind_ok]
    obtain ⟨s', hw, -, -, -, inv'⟩ := bare_withdraw_own_spec inv addr
    rw [hw]
    let own' := q.nd.own.filter (fun o => o.address != ip6Of addr)
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with
      own := own' } }
    have hallow : _root_.Link.Nd.Host.AddressRequestAllowed c.transmits s.now.val q.nd.own
        (readAddressRequest (.Withdraw addr)) own' [] := by
      left; refine ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, rfl, rfl⟩
    have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Withdraw addr)) own' []) q' := by
      refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inr ⟨hallow, trivial, none, (fun _ h => by cases h), (fun _ => rfl), ?_⟩⟩
      simp [q', hqat, readAddressRequest, inv.dups_nil, inv.nd_owedNa_nil, inv.nd_not_missed, _root_.Link.Calls.filterAssignedNa]
    exact ⟨s', own', [], q', rfl, hst, inv'⟩
  | Install addr anyc pref val =>
    unfold discovery.Link.request; dsimp only
    by_cases hlife : pref.isSome ∨ val.isSome
    · have hcond : (core.option.Option.is_some pref || core.option.Option.is_some val) = true := by
        rcases hlife with h | h <;> cases pref <;> cases val <;> simp at h ⊢
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc pref val)) q.nd.own []) q := by
        refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨inv.supportsLifetimes_eq, ?_⟩)), rfl, rfl, ?_⟩⟩
        · rcases hlife with h | h <;> [exact Or.inl (by cases pref <;> simp at h ⊢); exact Or.inr (by cases val <;> simp at h ⊢)]
        · rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
      exact ⟨s, q.nd.own, [], q, rfl, hst, inv⟩
    · have hnp : pref = none := by cases pref with | none => rfl | some _ => exfalso; exact hlife (Or.inl rfl)
      have hnv : val = none := by cases val with | none => rfl | some _ => exfalso; exact hlife (Or.inr rfl)
      subst hnp hnv
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      unfold discovery.Link.install Link.ipv6_disabled
      rw [Std.bind_ok]
      obtain ⟨hmcast_eq, -⟩ := LinkLayerNdCore.is_multicast_spec addr
      rw [hmcast_eq, Std.bind_ok]
      by_cases hdis : s.device_mtu.val < 1280
      · have hdis_b : decide (s.device_mtu < nd.MIN_LINK_MTU) = true :=
          decide_eq_true (by change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [nd.MIN_LINK_MTU]; exact hdis)
        simp only [hdis_b, Bool.true_or, ↓reduceIte]
        have hqdis : q.nd.ipv6Disabled = true := by
          rw [inv.nd_ipv6_disabled]; exact decide_eq_true hdis
        have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) q.nd.own []) q := by
          refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inl hqdis, rfl, rfl, ?_⟩⟩
          rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
        exact ⟨s, q.nd.own, [], q, rfl, hst, inv⟩
      · have hdis_b : decide (s.device_mtu < nd.MIN_LINK_MTU) = false :=
          decide_eq_false (fun hlt => hdis (by have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; exact this))
        simp only [hdis_b, Bool.false_or]
        have hqdis : q.nd.ipv6Disabled = false := by
          rw [inv.nd_ipv6_disabled]; exact decide_eq_false hdis
        by_cases hbad : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
        · have hb_t : ((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff)) = true := by
            rcases hbad with rfl | rfl | hm'
            · simp
            · simp
            · simp only [hm', decide_true, Bool.or_true]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hb_t)]
          have hnvalid : ¬ ∃ a : _root_.Link.Nd.Ip6, a.toList = bytes16 addr ∧
              _root_.Link.Nd.isUnspecified a = false ∧ _root_.Link.Nd.isLoopback a = false ∧ _root_.Link.Nd.isMulticast a = false := by
            rintro ⟨a, ha, hu, hl, hm⟩
            have ha_eq : a = ip6Of addr := Vector.ext fun i hi => by
              have := congrArg (fun l => l[i]?) (ha.trans (LinkLayerState.ip6Of_toList addr).symm)
              simpa [Vector.getElem?_toList, hi] using this
            subst ha_eq
            rcases hbad with rfl | rfl | hm'
            · rw [(LinkLayerNdCore.isUnspecified_ip6Of_iff 0#u128).mpr rfl] at hu; cases hu
            · rw [(LinkLayerNdCore.isLoopback_ip6Of_iff 1#u128).mpr rfl] at hl; cases hl
            · have := (LinkLayerNdCore.isMulticast_ip6Of_iff addr).mpr hm'; rw [this] at hm; cases hm
          have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) q.nd.own []) q := by
            refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inr (Or.inl hnvalid), rfl, rfl, ?_⟩⟩
            rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
          exact ⟨s, q.nd.own, [], q, rfl, hst, inv⟩
        · have hnz : addr ≠ 0#u128 := fun h => hbad (Or.inl h)
          have hne1 : addr ≠ 1#u128 := fun h => hbad (Or.inr (Or.inl h))
          have hnm : addr.val / 2 ^ 120 ≠ 0xff := fun h => hbad (Or.inr (Or.inr h))
          have hb_f : ¬ (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff)) = true) := by
            rw [decide_eq_false hnz, decide_eq_false hne1, decide_eq_false hnm]; decide
          rw [ite_eq_right_of_eq_false _ _ (eq_false hb_f)]
          obtain ⟨prev, own_place_post⟩ := LinkLayerNdCore.own_place_spec s.nd addr inv.own_len_le
          have hprev := own_place_post.run
          rw [hprev, Std.bind_ok]
          have hdrop_any : ∀ b : Bool, (if b = true then ok s else discovery.Link.drop_owed_na Mem s addr) = ok s := by
            intro b; cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact bare_drop_owed_na_noop inv addr
            · rfl
          simp only [hdrop_any, Std.bind_ok]
          have hbind_const : ∀ {α β : Type} (r : Result α) (y : Result β), (∃ a, r = ok a) → (do let _ ← r; y) = y := by
            rintro _ _ r y ⟨a, rfl⟩; rw [Std.bind_ok]
          rw [hbind_const _ _ (by
            by_cases hlt : prev < s.nd.own_len
            · rw [ite_eq_left hlt, array_as_ref_eq, Std.bind_ok]
              obtain ⟨old, hold, -⟩ := LinkStationSend.ok_of_spec
                (Slice.index_usize_spec s.nd.own.to_slice prev (by
                  have hlt_v : prev.val < s.nd.own_len.val := hlt
                  have hsown4 : s.nd.own.val.length = 4 := s.nd.own.property
                  simp [Slice.length, Array.val_to_slice, hsown4]; have := inv.own_len_le; omega))
              rw [hold, Std.bind_ok]; cases old.state <;> simp only [Std.bind_ok] <;> exact ⟨_, rfl⟩
            · rw [ite_eq_right hlt]; exact ⟨false, rfl⟩)]
          obtain ⟨s1, hw1, hs1_eq, hs1_len_le, hs1_take, inv1⟩ := bare_withdraw_own_spec inv addr
          rw [hw1, Std.bind_ok]
          have hcap4 : nd.Nd.own_capacity Mem s1.nd = ok 4#usize := by
            unfold nd.Nd.own_capacity; rw [bare_own_ref, Std.bind_ok]
            congr 1; exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s1.nd.own.property])
          rw [hcap4, Std.bind_ok]
          have hsown4 : s.nd.own.val.length = 4 := s.nd.own.property
          have hs1own4 : s1.nd.own.val.length = 4 := s1.nd.own.property
          by_cases hfull : s1.nd.own_len = 4#usize
          · rw [ite_eq_left hfull]
            have hs_len4 : s.nd.own_len.val = 4 := by
              have := inv.own_len_le
              have h1 : s1.nd.own_len.val = 4 := by rw [hfull]; rfl
              omega
            have hnot_in : ¬ (q.nd.own.any fun o => o.address.toList == bytes16 addr) = true := by
              intro hany; rw [inv.own_eq, List.any_map, List.any_eq_true] at hany
              obtain ⟨x, hx, hxp⟩ := hany
              have hxp' : (ip6Of x.address).toList = bytes16 addr := by simpa [Function.comp_def] using hxp
              rw [LinkLayerState.ip6Of_toList] at hxp'
              have hxa : x.address = addr := bytes16_inj hxp'
              have hlt_len : (s1.nd.own.val.take s1.nd.own_len.val).length < (s.nd.own.val.take s.nd.own_len.val).length := by
                rw [hs1_take]; exact List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp [hxa]⟩
              simp [List.length_take, hs1own4, hsown4, hfull, hs_len4] at hlt_len
            have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) q.nd.own []) q := by
              refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)), rfl, rfl, ?_⟩⟩
              · simp [inv.maxAddrs6_eq, inv.dups_nil, inv.own_eq, List.length_take, hsown4, hs_len4]
              · cases h : (q.nd.own.any fun o => o.address.toList == bytes16 addr) <;> [rfl; exact absurd h hnot_in]
              · simp [inv.dups_nil]
              · rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
            have hs1_inv : BareIpInv c s1 q := by
              have hfq : q.nd.own.filter (fun o => o.address != ip6Of addr) = q.nd.own := by
                rw [List.filter_eq_self]; intro o ho; simp [bne_iff_ne]; intro heq
                apply hnot_in; rw [List.any_eq_true]; exact ⟨o, ho, by simp [heq, LinkLayerState.ip6Of_toList]⟩
              simpa [hfq] using inv1
            exact ⟨s1, q.nd.own, [], q, rfl, hst, hs1_inv⟩
          · rw [ite_eq_right hfull]
            have hs1_lt4 : s1.nd.own_len.val < 4 := by have := inv1.own_len_le; have : s1.nd.own_len.val ≠ 4 := fun e => hfull (UScalar.eq_of_val_eq e); omega
            have hm1 : s1.medium = .Ip := inv1.medium
            have hen1 : s1.nd.enabled = .No := inv1.enabled_no
            have hs1_re : ({
                medium := .Ip, receive_limit := s1.receive_limit, device_mtu := s1.device_mtu, address := s1.address, addresses := s1.addresses, addresses_len := s1.addresses_len,
                ipv4_broadcasts := s1.ipv4_broadcasts, broadcasts_capacity := s1.broadcasts_capacity, broadcasts_len := s1.broadcasts_len, neighbours := s1.neighbours, neighbours_used := s1.neighbours_used, neighbour_hint := s1.neighbour_hint, keep_ms := s1.keep_ms, unreachable_ms := s1.unreachable_ms,
                resolution_serial := s1.resolution_serial
                nd := {
                  own := s1.nd.own, own_len := s1.nd.own_len, cache := s1.nd.cache, routers := s1.nd.routers,
                  base_reachable_ms := s1.nd.base_reachable_ms, reachable_ms := s1.nd.reachable_ms,
                  retrans_ms := s1.nd.retrans_ms, cur_hop_limit := s1.nd.cur_hop_limit,
                  link_mtu := s1.nd.link_mtu, dad_transmits := s1.nd.dad_transmits,
                  solicitations := s1.nd.solicitations,
                  solicit_at := s1.nd.solicit_at, random := s1.nd.random, nonces := s1.nd.nonces, generation := s1.nd.generation,
                  router_told := s1.nd.router_told, router_next := s1.nd.router_next,
                  dests := s1.nd.dests, enabled := .No, enabled_at := s1.nd.enabled_at,
                  rs_delay := s1.nd.rs_delay, last_rs := s1.nd.last_rs, ns_unheld := s1.nd.ns_unheld,
                  dest_next := s1.nd.dest_next },
                owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len,
                owed_up := s1.owed_up, owed_up_start := s1.owed_up_start, owed_up_len := s1.owed_up_len,
                upward_notices := s1.upward_notices,
                now := s1.now, due := s1.due, arp_due := s1.arp_due, deferred := s1.deferred, last_deferral := s1.last_deferral, prior_deferral := s1.prior_deferral } : ArrayLink) = s1 := by
              cases s1 with | mk m _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ =>
                cases nd0; simp only at hm1 hen1; subst hm1 hen1; rfl
            simp only [hm1, hen1, Std.bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hs1_re]
            have hnew_own : discovery.Link.new_own Mem s1 s.now addr anyc =
                ok ({ nd.NO_OWN with address := addr, anycast := anyc, state := .Assigned }, s1) := by
              unfold discovery.Link.new_own
              obtain ⟨b_nd, hb_nd⟩ : ∃ b, nd.needs_dad s1.nd.dad_transmits anyc = ok b := by
                unfold nd.needs_dad; exact ⟨_, rfl⟩
              have hs1_m : { s1 with medium := .Ip } = s1 := by cases s1; simp only at hm1; subst hm1; rfl
              simp [hm1, hb_nd, hs1_m]
            rw [hnew_own, Std.bind_ok]
            simp only [uncurry_apply_pair, Std.bind_ok]
            let newOwn : nd.Own := { nd.NO_OWN with address := addr, anycast := anyc, state := .Assigned }
            obtain ⟨⟨_, ho_back⟩, ho_mut, -, ho_back_val⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s1.nd.own.to_slice s1.nd.own_len
                (by simp [Slice.length, Array.val_to_slice, hs1own4]; exact hs1_lt4))
            obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := s1.nd.own_len) (y := 1#usize) (bare_usize_add1_bound (by omega)))
            have hl1e : l1.val = s1.nd.own_len.val + 1 := by simpa using hl1v
            let sl1 : Slice nd.Own := ho_back newOwn
            let arr1 : Std.Array nd.Own 4#usize := arrayMutBack s1.nd.own sl1
            have harr1_val : arr1.val = s1.nd.own.val.set s1.nd.own_len.val newOwn := by
              have hb : sl1.val = s1.nd.own.val.set s1.nd.own_len.val newOwn := by
                rw [show sl1 = s1.nd.own.to_slice.set s1.nd.own_len newOwn from congrFun ho_back_val newOwn,
                  slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s1.nd.own sl1 (by rw [hb, List.length_set, hs1own4]; rfl)).trans hb
            have htake1 : arr1.val.take l1.val = s1.nd.own.val.take s1.nd.own_len.val ++ [newOwn] := by
              rw [hl1e, harr1_val]
              apply List.ext_getElem
              · simp [List.length_take, hs1own4]; omega
              · intro j hj1 hj2
                have hj_le : j ≤ s1.nd.own_len.val := by simp [List.length_take, hs1own4] at hj1; omega
                by_cases hjeq : j = s1.nd.own_len.val
                · subst hjeq; simp [List.getElem_take, List.getElem_set_self, List.getElem_append_right, List.length_take, hs1own4, Nat.min_eq_left (Nat.le_of_lt hs1_lt4)]
                · have hjlt : j < s1.nd.own_len.val := by omega
                  simp [List.getElem_take, List.getElem_set_ne (Ne.symm hjeq), List.getElem_append_left, List.length_take, hs1own4, Nat.min_eq_left (Nat.le_of_lt hs1_lt4), hjlt]
            let s2 : ArrayLink := { s1 with nd := { s1.nd with own := arr1, own_len := l1, generation := core.num.U64.wrapping_add s1.nd.generation 1#u64 } }
            obtain ⟨_, s3, owe_up_any_post⟩ :=
              LinkLayerNdCore.owe_up_any_spec s2 (.Address (.Assigned addr)) inv1.owed_up_start_lt
                (Nat.le_trans inv1.owed_up_len_le (Nat.le_trans inv1.upward_notices_le (by decide)))
                (Nat.le_trans inv1.upward_notices_le (by decide))
            have howe := owe_up_any_post.run
            have hs3_st := owe_up_any_post.start_eq
            have hs3_eq := owe_up_any_post.frame
            have hs3_ring := owe_up_any_post.ring
            have hs3_le : s3.owed_up_len.val ≤ s3.upward_notices.val := by
              have s2Up : s2.upward_notices = s.upward_notices := by dsimp only [s2]; rw [hs1_eq]
              have inputBound : s2.owed_up_len.val ≤ s.upward_notices.val := by
                rw [← s2Up]; exact inv1.owed_up_len_le
              have upEq : s3.upward_notices = s.upward_notices := by rw [hs3_eq, s2Up]
              have length := congrArg List.length hs3_ring
              rw [s2Up] at length
              rw [upEq]
              by_cases room : s2.owed_up_len.val < s.upward_notices.val
              · simp [ringElems, _root_.Link.Calls.pushOwedUp, Nat.not_le.mpr room] at length
                omega
              · simp [ringElems, _root_.Link.Calls.pushOwedUp, Nat.le_of_not_gt room] at length
                omega
            have hvalid : _root_.Link.Nd.isUnspecified (ip6Of addr) = false ∧
                _root_.Link.Nd.isLoopback (ip6Of addr) = false ∧
                _root_.Link.Nd.isMulticast (ip6Of addr) = false :=
              ⟨by cases h : _root_.Link.Nd.isUnspecified (ip6Of addr); rfl; exact absurd ((LinkLayerNdCore.isUnspecified_ip6Of_iff addr).mp h) hnz,
               by cases h : _root_.Link.Nd.isLoopback (ip6Of addr); rfl; exact absurd ((LinkLayerNdCore.isLoopback_ip6Of_iff addr).mp h) hne1,
               by cases h : _root_.Link.Nd.isMulticast (ip6Of addr); rfl; exact absurd ((LinkLayerNdCore.isMulticast_ip6Of_iff addr).mp h) hnm⟩
            let own' : List _root_.Link.Nd.Host.OwnAddress :=
              q.nd.own.filter (fun o => o.address != ip6Of addr) ++ [⟨ip6Of addr, anyc, .assigned false, none, none⟩]
            let rep : _root_.StackBoundary.AddressReport := .assigned (bytes16 addr)
            let q' : _root_.Link.Calls.State :=
              { q with nd := { q.nd with
                  own := own'
                  owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp [.report rep]
                  started := fun x => if x.toList = bytes16 addr then s.now.val else q.nd.started x
                  dadTimes := fun x => if x.toList = bytes16 addr then [] else q.nd.dadTimes x
                  dadRefused := fun x => if x.toList = bytes16 addr then none else q.nd.dadRefused x
                  dadNonce := fun x => if x.toList = bytes16 addr then none else q.nd.dadNonce x } }
            have hallow : _root_.Link.Nd.Host.AddressRequestAllowed c.transmits s.now.val q.nd.own
                (readAddressRequest (.Install addr anyc none none)) own' [rep] := by
              left; refine ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, hvalid.1, hvalid.2.1, hvalid.2.2, ?_⟩
              simp [inv.transmits_zero, _root_.Link.Nd.Host.NeedsDad, _root_.Link.Nd.Host.without,
                _root_.Link.Nd.expiration, _root_.Link.Nd.Host.lifetimeOf, own', rep]
            have hcap_ok : c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = false ∨
                (q.nd.own.any fun o => o.address.toList == bytes16 addr) = true ∨
                (q.dups.any fun d => d.1.toList == bytes16 addr) = true := by
              by_cases hin : (q.nd.own.any fun o => o.address.toList == bytes16 addr) = true
              · exact Or.inr (Or.inl hin)
              · left; simp only [inv.maxAddrs6_eq, inv.dups_nil, List.map_nil, List.eraseDups_nil, List.length_nil, Nat.add_zero, Option.any_some, decide_eq_false_iff_not]
                have hflt_eq : (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) = s.nd.own.val.take s.nd.own_len.val := by
                  rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]; intro heq
                  have heq' : x.address = addr := UScalar.eq_of_val_eq heq
                  apply hin; rw [inv.own_eq, List.any_map, List.any_eq_true]; exact ⟨x, hx, by simp [heq', LinkLayerState.ip6Of_toList]⟩
                have hlen_eq : s1.nd.own_len.val = s.nd.own_len.val := by
                  have := congrArg List.length hs1_take
                  rw [hflt_eq, List.length_take, List.length_take, hs1own4, hsown4] at this
                  have := inv1.own_len_le; have := inv.own_len_le; omega
                rw [inv.own_eq, List.length_map, List.length_take, hsown4]; omega
            have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) own' [rep]) q' := by
              refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inr ⟨hallow, ⟨hqdis, ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, hvalid⟩, Or.inr ⟨rfl, rfl⟩, hcap_ok⟩, none, (fun _ h => by cases h), (fun _ => rfl), ?_⟩⟩
              simp [q', hqat, readAddressRequest, inv.dups_nil, inv.nd_owedNa_nil, inv.nd_enabled_none, inv.bareIp_true,
                inv.nd_not_missed, _root_.Link.Calls.filterAssignedNa, _root_.Link.Calls.pushOwedUp]
            have inv3 : BareIpInv c s3 q' := by
              rw [hs3_eq]
              exact
                (LinkBareIpFrame.inv_frame inv1 [.owedUp, .owedUpLen, .ndOwn, .ndOwnLen, .ndGeneration] [.ndOwn, .ndStarted, .ndDadTimes, .ndOwedUp, .ndDadRefused, .ndDadNonce]
                  (by frame_same [hs1_take, hs1own4, hs3_ring])
                  (by frame_same)
                  (by
                    bare_frame_rest
                    case ownLenLe =>
                      change l1.val ≤ 4; omega
                    case ownNodup =>
                      change ((arr1.val.take l1.val).map (·.address)).Nodup
                      rw [htake1, List.map_append, List.map_singleton, List.nodup_append]
                      refine ⟨inv1.own_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
                      simp at hy; subst hy; rw [hs1_take, List.mem_map] at hx
                      obtain ⟨o, ho, rfl⟩ := hx
                      have hne := (List.mem_filter.mp ho).2
                      intro heq; rw [heq] at hne; simp at hne
                    case ownAssigned =>
                      intro i hi o ho
                      have hmem : o ∈ arr1.val.take l1.val := List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi]; exact ho)
                      rw [htake1, List.mem_append, List.mem_singleton] at hmem
                      rcases hmem with h1 | rfl
                      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h1
                        have hj_lt : j < s1.nd.own_len.val := by rw [List.length_take, hs1own4] at hj; omega
                        exact inv1.own_assigned j hj_lt o (by have h := List.getElem?_eq_getElem hj; rwa [List.getElem?_take_of_lt hj_lt, hget] at h)
                      · exact { nonzero := hnz, not_loopback := hne1, not_multicast := hnm, assigned := rfl,
                                 deadline_max := by simp [newOwn, nd.NO_OWN] }
                    case ownEq =>
                      change own' = (arr1.val.take l1.val).map _
                      rw [htake1, List.map_append, List.map_singleton, ← inv1.own_eq]
                    case owedUpLenLe =>
                      rw [← hs3_eq]; exact hs3_le
                    case owedUpEq =>
                      change _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp [.report rep] =
                        (ringElems s3.owed_up.val s2.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp
                      rw [← hs3_st, hs3_ring, inv.maxOwedUp_eq]; dsimp only [s2]; rw [hs1_eq]
                      rw [← inv.owed_up_eq]; rfl))
            refine ⟨s3, own', [rep], q', ?_, hst, inv3⟩
            rw [array_as_mut_eq, Std.bind_ok]; simp only [uncurry_apply_pair]
            rw [ho_mut, Std.bind_ok]; simp only [uncurry_apply_pair]
            rw [hl1, Std.bind_ok, lift, Std.bind_ok]
            simp only [↓reduceIte]
            change (do let (_, self5) ← Link.owe_up Mem s2 (.Address (.Assigned addr)); ok self5) = ok s3
            rw [howe, Std.bind_ok]; simp only [uncurry_apply_pair]

/-- No neighbour is held on bare IP, so a confirmation changes nothing. -/
theorem bare_confirm6_noop {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) {now : U64} {cf : fictionet_interface_packets.Confirm} :
    discovery.Link.confirm6 Mem s now cf = ok s := by
  obtain ⟨pl, place_post⟩ := LinkLayerNdCore.place_spec s.nd cf.neighbor
  have hpl := place_post.run
  have hple := place_post.idx_le
  have hplt := place_post.found
  have hpl8 : pl = 8#usize := by
    apply UScalar.eq_of_val_eq; by_contra hne
    have h8v : (8#usize).val = 8 := rfl
    have hlt : pl.val < 8 := by omega
    obtain ⟨hnz, nb, hnb_get, hnb_addr⟩ := hplt hlt
    rw [← hnb_addr] at hnz
    exact hnz (inv.cache_empty nb (List.mem_of_getElem? hnb_get))
  rw [hpl8] at hpl
  have hentry : nd.Nd.entry Mem s.nd cf.neighbor = ok none := by
    unfold nd.Nd.entry
    rw [hpl, Std.bind_ok, bare_cache_ref, Std.bind_ok]
    have hlen8 : s.nd.cache.to_slice.len = 8#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.nd.cache.property])
    simp [hlen8]
  unfold discovery.Link.confirm6 Link.ipv6_disabled
  rw [Std.bind_ok]
  by_cases hdis : s.device_mtu < nd.MIN_LINK_MTU
  · simp [hdis]
  · simp only [hdis, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hentry, Std.bind_ok]
    have hnud : nd.nud_step none nd.Event.UpperConfirm = ok (none, nd.NO_ACTIONS) := by
      exact LinkEffect.nud_step_none_confirm
    rw [hnud, Std.bind_ok]
    change discovery.Link.apply6 Mem s now cf.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes = ok s
    unfold discovery.Link.apply6
    simp only [LinkEffect.no_actions_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl, LinkLayerNdCore.cache_len_eq,
      show ¬ (8#usize < 8#usize) by decide]

theorem bare_call {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (call : fictionet_interface_packets.LinkCall) (hrel : BareIpRel c s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      BareIpRel c s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨hadv, hnow1, hstep_t, inv1⟩ := bare_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  let q1 : _root_.Link.Calls.State := q.at now1.val
  change now1.val = max s.now.val (min now.val (U64.max - 1)) at hnow1
  change BareIpInv c s1 q1 at inv1
  have hclk_eq := bare_clock_eq_max hrun inv now
  change ∃ x s' es, Link.call Mem s now call = ok (x, s') ∧ _
  unfold Link.call
  rw [hadv, Std.bind_ok]
  cases call with
  | Address4 rq =>
    dsimp only
    obtain ⟨s', q', bare_address4_post⟩ := bare_address4_spec inv1 rq
    have ha4 := bare_address4_post.run
    have hst := bare_address4_post.step
    have inv' := bare_address4_post.inv
    rw [ha4, Std.bind_ok]
    let es := [_root_.Link.Calls.Ev.tick now1.val, .address4 (readAddress4Request rq)]
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
    have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
      (xs := [.above (.call (.Address4 rq)), .up (.answer .Done)])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by cases rq <;> simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readAddress4Request, bytes4, _root_.Link.Calls.linkBytes4])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s', es, rfl, ⟨q', hrun', hkept', inv'⟩,
      fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      bare_onTime hrun' inv' _ _⟩
  | Address rq =>
    dsimp only
    obtain ⟨s', own', reps, q', hrq, hst, inv'⟩ := bare_request_spec inv1 rq
    rw [hrq, Std.bind_ok]
    let es := [_root_.Link.Calls.Ev.tick now1.val, .request now1.val (readAddressRequest rq) own' reps]
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
    have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
      (xs := [.above (.call (.Address rq)), .up (.answer .Done)])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by cases rq <;> simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readAddressRequest, bytes16, _root_.Link.Calls.linkBytes16])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s', es, rfl, ⟨q', hrun', hkept', inv'⟩,
      fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      bare_onTime hrun' inv' _ _⟩
  | Confirm cf =>
    dsimp only
    rw [bare_confirm6_noop inv1, Std.bind_ok]
    have hmiss : _root_.Link.Calls.missedAt c q1.nd now1.val false := by
      simp [_root_.Link.Calls.missedAt, inv1.nd_not_missed, bare_not_overdue inv1 now1.val]
    have hq1_at : q1.at now1.val = q1 := LinkLayerNdWire.state_at_self inv1.clock_eq
    -- the confirmation clears any failure cooldown for the neighbor
    let q1' : _root_.Link.Calls.State := { q1 with nd := { q1.nd with
      failedUntil := fun x => if x = ip6Of cf.neighbor then none else q1.nd.failedUntil x } }
    have inv1' : BareIpInv c s1 q1' := { inv1 with }
    have hst : _root_.Link.Calls.Step c q1 (.confirm now1.val (readConfirm cf)) q1' := by
      refine ⟨by rw [inv1.clock_eq], false, hmiss, Or.inl ⟨ip6Of cf.neighbor, LinkLayerState.ip6Of_toList cf.neighbor, ?_⟩⟩
      have hcache := inv1.nd_cache_none (ip6Of cf.neighbor)
      have hnud_none : _root_.Link.Nd.Host.nudStep (q1.nd.cache (ip6Of cf.neighbor))
          (_root_.Link.Nd.Host.Confirm.event (readConfirm cf)) = (none, []) := by
        rw [hcache]; rfl
      have hact_nil : ∀ (n : _root_.Link.Calls.NdState) (a : _root_.Link.Nd.Ip6), n.act a [] = n := by
        intro n a; unfold _root_.Link.Calls.NdState.act
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, List.append_nil, _root_.Link.Calls.pushOwedUp_nil]
      simp only [hnud_none, Option.any_none, hact_nil, hq1_at]
      have hset : { q1.nd.setObservedEntry now1.val (ip6Of cf.neighbor) none false with missedDeadline := false } =
          { q1.nd with failedUntil := fun x => if x = ip6Of cf.neighbor then none else q1.nd.failedUntil x } := by
        have hm := inv1.nd_not_missed
        have hns := inv1.nd_owedNs_nil
        unfold _root_.Link.Calls.NdState.setObservedEntry _root_.Link.Calls.NdState.setEntry
        simp only [hcache, Option.map_none, ne_eq, not_true_eq_false, decide_false, Bool.or_self,
          Bool.false_eq_true, and_false, ↓reduceIte, hns, List.filter_nil]
        cases hnd : q1.nd
        simp only [hnd] at hcache hm hns
        subst hm hns
        congr 1
        funext x; split_ifs with hx
        · subst hx; exact hcache.symm
        · rfl
      rw [hset]
    let es := [_root_.Link.Calls.Ev.tick now1.val, .confirm now1.val (readConfirm cf)]
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
    have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
      (xs := [.above (.call (.Confirm cf)), .up (.answer .Done)])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readConfirm, bytes16, _root_.Link.Calls.linkBytes16])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s1, es, rfl, ⟨q1', hrun', hkept', inv1'⟩,
      fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      bare_onTime hrun' inv1' _ _⟩
  | Report addr =>
    dsimp only
    unfold discovery.Link.report
    obtain ⟨pl, own_place_post⟩ := LinkLayerNdCore.own_place_spec s1.nd addr inv1.own_len_le
    have hpl := own_place_post.run
    have hple := own_place_post.le
    have hprev_ne := own_place_post.before
    have hplt := own_place_post.found
    rw [hpl, Std.bind_ok]
    by_cases heq : pl = s1.nd.own_len
    · rw [ite_eq_left heq, Std.bind_ok]
      have hrep_none : q1.reportOf (ip6Of addr).toList = none := by
        unfold _root_.Link.Calls.State.reportOf
        rw [inv1.dups_nil, inv1.own_eq, List.any_map]
        split_ifs with h
        · exfalso; rw [List.any_eq_true] at h
          obtain ⟨o, ho, hpred⟩ := h
          simp only [Function.comp_def, Bool.and_true, beq_iff_eq] at hpred
          rw [LinkLayerState.ip6Of_toList, LinkLayerState.ip6Of_toList] at hpred
          have ho_addr : o.address = addr := bytes16_inj hpred
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
          have hs1own4 : s1.nd.own.val.length = 4 := s1.nd.own.property
          have hj_lt : j < s1.nd.own_len.val := by rw [List.length_take, hs1own4] at hj; omega
          have h1 := List.getElem?_eq_getElem hj; rw [List.getElem?_take_of_lt hj_lt, hget] at h1
          exact hprev_ne j (by rw [heq]; exact hj_lt) (by simp [h1, ho_addr])
        · rfl
      have hst : _root_.Link.Calls.Step c q1 (.queryReport (ip6Of addr).toList none) q1 := ⟨hrep_none.symm, rfl⟩
      let es := [_root_.Link.Calls.Ev.tick now1.val, .queryReport (ip6Of addr).toList none]
      have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
      have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
        (xs := [.above (.call (.Report addr)), .up (.answer .Unreported)])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkBytes16, LinkLayerState.ip6Of_toList, bytes16])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Unreported, s1, es, rfl, ⟨q1, hrun', hkept', inv1⟩,
        fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
        bare_onTime hrun' inv1 _ _⟩
    · rw [ite_eq_right heq]
      have hplt_v : pl.val < s1.nd.own_len.val := by have : pl.val ≠ s1.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
      obtain ⟨op, hop_get, hop_addr⟩ := hplt hplt_v
      have hpl4 : pl.val < 4 := by have := inv1.own_len_le; omega
      obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.nd.own.to_slice pl (by simp [Slice.length, Array.val_to_slice, s1.nd.own.property]; exact hpl4))
      have ho0_eq : o0 = op := by
        have h1 := List.getElem?_eq_getElem (show pl.val < s1.nd.own.val.length by rw [s1.nd.own.property]; exact hpl4)
        rw [hop_get] at h1; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h1.symm
      subst ho0_eq
      have hst_ass := (inv1.own_assigned pl.val hplt_v o0 hop_get).assigned
      rw [bare_own_ref, Std.bind_ok, ho0, Std.bind_ok, hst_ass, Std.bind_ok]
      have hrep_some : q1.reportOf (ip6Of addr).toList = some (.assigned (ip6Of addr).toList) := by
        unfold _root_.Link.Calls.State.reportOf
        rw [inv1.own_eq, List.any_map]
        rw [ite_eq_left (by
          rw [List.any_eq_true]
          exact ⟨o0, List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hplt_v]; exact hop_get), by simp [hop_addr]⟩)]
      have hst : _root_.Link.Calls.Step c q1 (.queryReport (ip6Of addr).toList (some (.assigned (ip6Of addr).toList))) q1 := ⟨hrep_some.symm, rfl⟩
      let es := [_root_.Link.Calls.Ev.tick now1.val, .queryReport (ip6Of addr).toList (some (.assigned (ip6Of addr).toList))]
      have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
      have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
        (xs := [.above (.call (.Report addr)), .up (.answer (.Reported (.Assigned addr)))])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkBytes16, LinkLayerState.ip6Of_toList, bytes16])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressReportOf, _root_.Link.Calls.linkBytes16, LinkLayerState.ip6Of_toList, bytes16])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Reported (.Assigned addr), s1, es, rfl, ⟨q1, hrun', hkept', inv1⟩,
        fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
        bare_onTime hrun' inv1 _ _⟩
  | Parameters =>
    dsimp only
    unfold discovery.Link.parameters
    rw [default_router_eq _ (by rw [inv1.router_next_zero]; decide), Std.bind_ok]
    let p : fictionet_interface_packets.LinkParameters :=
      ⟨s1.nd.link_mtu, s1.nd.cur_hop_limit, selectedRouter s1.nd⟩
    have hsel : selectedRouter s1.nd = 0#u128 := selectedRouter_eq_zero inv1.routers_empty
    have hp_eq : _root_.Link.Calls.linkParametersOf p = q1.nd.vars.parameters none := by
      simp [p, _root_.Link.Calls.linkParametersOf, _root_.Link.Nd.Host.Variables.parameters, inv1.s_mtu, inv1.s_hop,
        inv1.vars_mtu, inv1.vars_hop, hsel]
    have hst : _root_.Link.Calls.Step c q1 (.queryParameters (q1.nd.vars.parameters none)) q1 :=
      ⟨⟨none, inv1.nd_routers_none, rfl⟩, rfl⟩
    let es := [_root_.Link.Calls.Ev.tick now1.val, .queryParameters (q1.nd.vars.parameters none)]
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
    have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
      (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, hp_eq])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Parameters p, s1, es, by simp only [Std.bind_ok]; rfl, ⟨q1, hrun', hkept', inv1⟩,
      fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      bare_onTime hrun' inv1 _ _⟩

theorem bare_pull_idle {c : _root_.Link.Calls.Config} {s q}
    (inv : BareIpInv c s q) (now : U64) {p s'}
    (run : linkTakes.pull s now = ok (p, s')) :
    match p with
    | .Taken => False
    | .Nothing => s.owed_up_len = 0#usize ∧ s'.owed_up_len = s.owed_up_len
    | .Up _ => True := by
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    Mem s now = _ at run
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at run
  by_cases fast : (s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true fast), ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fast).1).1, rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fast)] at run
    unfold Link.pull_owed at run
    obtain ⟨advance, _, _, ticked⟩ := bare_tick inv now
    let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now }
    have nd : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s1 := by
      split_ifs
      · exact bare_timers_noop ticked
      · rfl
    have scan : (if s1.now ≥ s1.arp_due then Link.fail_due_arp Mem s1 s1.now else ok s1) = ok s1 := by
      split_ifs
      · exact fail_due_arp_idle s1 s1.now (fun row member => (ticked.nb_idle row member).1)
      · rfl
    rw [advance, Std.bind_ok, nd, Std.bind_ok, scan, Std.bind_ok] at run
    by_cases empty : s1.owed_up_len = 0#usize
    · rw [ite_eq_left empty, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨empty, rfl⟩
    · rw [ite_eq_right empty] at run
      obtain ⟨_, _, run⟩ := LinkLayerReceive.bind_eq_ok_iff run
      obtain ⟨item, _, run⟩ := LinkLayerReceive.bind_eq_ok_iff run
      obtain ⟨_, _, run⟩ := LinkLayerReceive.bind_eq_ok_iff run
      obtain ⟨_, _, run⟩ := LinkLayerReceive.bind_eq_ok_iff run
      obtain ⟨_, _, run⟩ := LinkLayerReceive.bind_eq_ok_iff run
      obtain ⟨_, _, run⟩ := LinkLayerReceive.bind_eq_ok_iff run
      have emptyPacket : core.array.Array.index
          (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
          EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
      cases item <;> simp only [lift, Std.bind_ok, emptyPacket, ok.injEq, Prod.mk.injEq] at run <;>
        obtain ⟨rfl, _⟩ := run <;> trivial

end LinkLayerBareIp
