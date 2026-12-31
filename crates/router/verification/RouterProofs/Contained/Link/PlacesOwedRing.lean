import RouterProofs.Contained.Link.PlacesLinkProofs
import RouterProofs.Top.GlueNonPoll
import RouterProofs.Top.GlueSettlePres
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Discovery.DropOwedNa
import LinkLayer.Effect.Discovery.ResolveOwedNa
import LinkLayer.Effect.Discovery.Install
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.OweUp
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # Owed-ring and address-table operation helpers on `Places`

Proves:
1. Shared `PLink` owed-ring list helpers (`owedList_eq_ringElems`,
   `places_pop_owed_list`, `places_sweep_owed_sublist`, `places_sweep_owed_filter`).
2. Exact IPv4 (`Link::address4`) and IPv6 (`discovery::Link::request`)
   address-table and owed-queue effects on router `Places` links.
3. Full Ethernet `Used::replace` preservation for `PlacesOwnInv`,
   `PlacesUntestedInv`, `PlacesOwedInv`, and all unchanged link state fields. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Shared owed-ring helpers on `PLink` -/

theorem owedList_eq_ringElems (l : PLink) :
    owedList l = LinkLayerState.ringElems l.owed.val l.owed_start.val l.owed_len.val 8 := by
  unfold owedList LinkLayerState.ringElems
  have h8 : l.owed.val.length = 8 := l.owed.property
  induction (List.range l.owed_len.val) with
  | nil => rfl
  | cons k ks ih =>
    have hlt : (l.owed_start.val + k) % 8 < l.owed.val.length := by rw [h8]; omega
    simp only [List.filterMap_cons, List.map_cons, List.getElem?_eq_getElem hlt,
      LinkStationSend.getD_eq _ _ _ hlt, ih]

theorem owedList_length (l : PLink) : (owedList l).length = l.owed_len.val := by
  rw [owedList_eq_ringElems]; simp [LinkLayerState.ringElems]

/-- Exact owed-ring effect of `Link::pop_owed` on a router `Places` link. -/
theorem places_pop_owed_list {l l' : PLink} {offset : Usize} {item : Owed}
    (hs : l.owed_start.val < 8) (hlen : l.owed_len.val ≤ 8)
    (hoff : offset.val < l.owed_len.val)
    (hpop : Link.pop_owed Effect.Places.placesMem l offset = ok (item, l')) :
    l'.owed_start.val < 8 ∧ l'.owed_len.val = l.owed_len.val - 1 ∧
    l' = { l with owed := l'.owed, owed_start := l'.owed_start, owed_len := l'.owed_len } ∧
    owedList l = (owedList l).take offset.val ++ item :: (owedList l).drop (offset.val + 1) ∧
    owedList l' = (owedList l).take offset.val ++ (owedList l).drop (offset.val + 1) ∧
    (owedList l').Sublist (owedList l) := by
  have h8 : l.owed.val.length = 8 := l.owed.property
  have hlen8 : l.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, h8])
  have hoff8 : offset.val < 8 := by omega
  obtain ⟨idx, hidx, hidxv⟩ := LinkLayerState.ring_at_spec l.owed_start offset 8#usize hs hoff8
  have h8v : (8#usize).val = 8 := rfl
  rw [h8v] at hidxv
  have hidx8 : idx.val < 8 := by rw [hidxv]; omega
  obtain ⟨it0, hit0, hit0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec l.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, h8]; exact hidx8))
  have hsplit_of : ∀ (hitem : it0 = item),
      owedList l = (owedList l).take offset.val ++ item :: (owedList l).drop (offset.val + 1) := by
    intro hitem
    have heq : item = l.owed.val.getD ((l.owed_start.val + offset.val) % 8) NOTHING_OWED := by
      have hlt : idx.val < l.owed.val.length := by rw [h8]; exact hidx8
      simp only [Array.val_to_slice] at hit0v
      rw [← hitem, hit0v, ← hidxv, LinkStationSend.getD_eq _ _ _ hlt]
    rw [owedList_eq_ringElems]
    have hrl : (LinkLayerState.ringElems l.owed.val l.owed_start.val l.owed_len.val 8).length = l.owed_len.val := by
      simp [LinkLayerState.ringElems]
    have hget : (LinkLayerState.ringElems l.owed.val l.owed_start.val l.owed_len.val 8)[offset.val]'(by omega) = item := by
      simp only [LinkLayerState.ringElems, List.getElem_map, List.getElem_range]; exact heq.symm
    conv_lhs => rw [← List.take_append_drop offset.val (LinkLayerState.ringElems l.owed.val l.owed_start.val l.owed_len.val 8)]
    rw [List.drop_eq_getElem_cons (by omega), hget]
  have hsub_of : ∀ (hsp : owedList l = (owedList l).take offset.val ++ item :: (owedList l).drop (offset.val + 1))
      (hr : owedList l' = (owedList l).take offset.val ++ (owedList l).drop (offset.val + 1)),
      (owedList l').Sublist (owedList l) := by
    intro hsp hr; rw [hr]; conv_rhs => rw [hsp]
    exact (List.Sublist.refl _).append (List.sublist_cons_self _ _)
  cases (LinkEffect.pop_owed_effect Effect.Places.placesMem l offset item l').mp hpop with
  | @first _ _ next cnt h0 hread hat hfound hnext hcnt =>
    change Array.Insts.CoreConvertAsRefSlice.as_ref l.owed = ok _ at hread
    rw [LinkLayerState.array_as_ref_eq] at hread; obtain rfl := Library.ok_inj hread
    rw [hlen8] at hat hnext
    obtain rfl := Library.ok_inj (hat.symm.trans hidx)
    obtain rfl := Library.ok_inj (hfound.symm.trans hit0)
    obtain ⟨st1, hst1, hst1v⟩ := LinkLayerState.after_spec l.owed_start 8#usize hs (by clear * -; scalar_tac)
    have hnext_eq : next = st1 := Library.ok_inj (hnext.symm.trans hst1)
    subst hnext_eq; rw [h8v] at hst1v
    have hsp := hsplit_of rfl
    have hring : owedList { l with owed_start := next, owed_len := cnt } =
        (owedList l).take offset.val ++ (owedList l).drop (offset.val + 1) := by
      rw [owedList_eq_ringElems, owedList_eq_ringElems]
      have ho0 : offset.val = 0 := by rw [h0]; rfl
      rw [ho0, List.take_zero, List.nil_append, ← hcnt,
        LinkLayerState.ringElems_pop l.owed.val l.owed_start.val _ 8 (by decide)]
      dsimp only; rw [hst1v]; rfl
    exact ⟨by dsimp only; rw [hst1v]; omega, by dsimp only; omega, rfl, hsp, hring, hsub_of hsp hring⟩
  | @later _ _ shifted _ _ cnt hne hread hat hfound hwrite hshift hcnt =>
    change Array.Insts.CoreConvertAsRefSlice.as_ref l.owed = ok _ at hread
    rw [LinkLayerState.array_as_ref_eq] at hread; obtain rfl := Library.ok_inj hread
    change Array.Insts.CoreConvertAsMutSlice.as_mut l.owed = ok _ at hwrite
    rw [LinkLayerState.array_as_mut_eq] at hwrite; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hwrite
    rw [hlen8] at hat
    obtain rfl := Library.ok_inj (hat.symm.trans hidx)
    obtain rfl := Library.ok_inj (hfound.symm.trans hit0)
    obtain ⟨s2, spost⟩ := LinkLayerArp.shift_owed_loop_spec l.owed_start l.owed_len hs hlen
      (l.owed_len.val - 1 - offset.val) l.owed.to_slice offset (by simp [h8]) hoff rfl
    have hsh_eq : shift_owed l.owed.to_slice l.owed_start l.owed_len offset = ok s2 := by
      unfold shift_owed; rw [hlen8]; exact spost.run
    have hsh_s2 : shifted = s2 := Library.ok_inj (hshift.symm.trans hsh_eq)
    subst hsh_s2
    have hsp := hsplit_of rfl
    have hbv : (LinkLayerState.arrayMutBack l.owed shifted).val = shifted.val :=
      LinkLayerState.arrayMutBack_val l.owed shifted (by rw [spost.len_eq]; rfl)
    have hring : owedList { l with owed := LinkLayerState.arrayMutBack l.owed shifted, owed_len := cnt } =
        (owedList l).take offset.val ++ (owedList l).drop (offset.val + 1) := by
      rw [owedList_eq_ringElems, owedList_eq_ringElems]
      apply List.ext_getElem
      · simp [LinkLayerState.ringElems]; omega
      · intro i hi1 hi2
        have hi1' : i < cnt.val := by simpa [LinkLayerState.ringElems] using hi1
        simp only [LinkLayerState.ringElems, List.getElem_map, List.getElem_range, hbv]
        by_cases hilt : i < offset.val
        · have h1 := spost.prefix_kept i hilt
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_take, List.getElem_map, List.getElem_range]
          have hlt2 : (l.owed_start.val + i) % 8 < shifted.val.length := by rw [spost.len_eq]; omega
          have hlt0 : (l.owed_start.val + i) % 8 < l.owed.val.length := by rw [h8]; omega
          rw [LinkStationSend.getD_eq _ _ _ hlt2, LinkStationSend.getD_eq _ _ _ hlt0]
          rw [LinkStationSend.getD_eq _ _ _ hlt2, Array.val_to_slice, LinkStationSend.getD_eq _ _ _ hlt0] at h1
          exact h1
        · have h1 := spost.shifted i (by omega) (by omega)
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_take, List.length_map, List.length_range,
            Nat.min_eq_left (Nat.le_of_lt hoff), List.getElem_drop, List.getElem_map, List.getElem_range]
          have hidx_eq : offset.val + 1 + (i - offset.val) = i + 1 := by omega
          rw [hidx_eq]
          have hlt2 : (l.owed_start.val + i) % 8 < shifted.val.length := by rw [spost.len_eq]; omega
          have hlt0 : (l.owed_start.val + (i + 1)) % 8 < l.owed.val.length := by rw [h8]; omega
          rw [LinkStationSend.getD_eq _ _ _ hlt2, LinkStationSend.getD_eq _ _ _ hlt0]
          rw [LinkStationSend.getD_eq _ _ _ hlt2, Array.val_to_slice, LinkStationSend.getD_eq _ _ _ hlt0] at h1
          exact h1
    exact ⟨hs, by dsimp only; omega, rfl, hsp, hring, hsub_of hsp hring⟩

theorem places_sweep_owed_sublist {gone : PLink → Owed → Result Bool} {l l' : PLink} {k : Usize}
    (hsweep : LinkEffect.SweepOwed Effect.Places.placesMem gone 8#usize l k l')
    (hs : l.owed_start.val < 8) (hlen : l.owed_len.val ≤ 8) :
    l'.owed_start.val < 8 ∧ l'.owed_len.val ≤ l.owed_len.val ∧ (owedList l').Sublist (owedList l) := by
  induction hsweep with
  | past _ => exact ⟨hs, le_refl _, .refl _⟩
  | keep _ _ _ _ ih => exact ih hs hlen
  | drop at_ _ pop _ ih =>
    obtain ⟨hs1, hlen1, _, _, _, hsub1⟩ := places_pop_owed_list hs hlen at_.here pop
    obtain ⟨hs', hlen', hsub'⟩ := ih hs1 (by omega)
    exact ⟨hs', by omega, hsub'.trans hsub1⟩

private theorem places_owedAt_split {l : PLink} {k : Usize} {item : Owed}
    (hs : l.owed_start.val < 8) (hlen : l.owed_len.val ≤ 8)
    (at_ : LinkEffect.OwedAt Effect.Places.placesMem 8#usize l k item) :
    owedList l = (owedList l).take k.val ++ item :: (owedList l).drop (k.val + 1) := by
  obtain ⟨more, place, ring, ringAt, read, found⟩ := at_
  have h8 : l.owed.val.length = 8 := l.owed.property
  have hk8 : k.val < 8 := by have : k.val < l.owed_len.val := more; omega
  obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec l.owed_start k 8#usize hs hk8
  have hpl_eq : place = p0 := Library.ok_inj (ringAt.symm.trans hp0)
  subst hpl_eq
  have h8v : (8#usize).val = 8 := rfl; rw [h8v] at hp0v
  have hp0lt : place.val < 8 := by rw [hp0v]; exact Nat.mod_lt _ (by decide)
  change Array.Insts.CoreConvertAsRefSlice.as_ref l.owed = ok ring at read
  rw [LinkLayerState.array_as_ref_eq] at read; obtain rfl := Library.ok_inj read
  obtain ⟨it0, hit0, hit0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec l.owed.to_slice place (by simp [Slice.length, Array.val_to_slice, h8]; exact hp0lt))
  have hit_eq : item = it0 := Library.ok_inj (found.symm.trans hit0)
  subst hit_eq
  have heq : item = l.owed.val.getD ((l.owed_start.val + k.val) % 8) NOTHING_OWED := by
    simp only [Array.val_to_slice] at hit0v
    rw [hit0v, ← hp0v, LinkStationSend.getD_eq _ _ _ (by rw [h8]; exact hp0lt)]
  rw [owedList_eq_ringElems]
  have hrl : (LinkLayerState.ringElems l.owed.val l.owed_start.val l.owed_len.val 8).length = l.owed_len.val := by
    simp [LinkLayerState.ringElems]
  have hk_lt : k.val < l.owed_len.val := more
  have hget : (LinkLayerState.ringElems l.owed.val l.owed_start.val l.owed_len.val 8)[k.val]'(by omega) = item := by
    simp only [LinkLayerState.ringElems, List.getElem_map, List.getElem_range]; exact heq.symm
  conv_lhs => rw [← List.take_append_drop k.val (LinkLayerState.ringElems l.owed.val l.owed_start.val l.owed_len.val 8)]
  rw [List.drop_eq_getElem_cons (by omega), hget]

theorem places_sweep_owed_filter {goes : Owed → Bool} {l l' : PLink} {k : Usize}
    (hsweep : LinkEffect.SweepOwed Effect.Places.placesMem (fun _ item => ok (goes item)) 8#usize l k l')
    (hs : l.owed_start.val < 8) (hlen : l.owed_len.val ≤ 8) :
    owedList l' = (owedList l).take k.val ++ ((owedList l).drop k.val).filter (fun item => !goes item) := by
  induction hsweep with
  | @past s k last =>
    have all : (owedList s).length ≤ k.val := by rw [owedList_length]; scalar_tac
    rw [List.take_of_length_le all, List.drop_eq_nil_of_le all, List.filter_nil, List.append_nil]
  | @keep s s' k next item at_ stays step _ ih =>
    have hsp := places_owedAt_split hs hlen at_
    have hk : k.val < (owedList s).length := by rw [owedList_length]; exact at_.here
    have htl : ((owedList s).take k.val).length = k.val := by rw [List.length_take]; omega
    have hafter : (owedList s).drop k.val = item :: (owedList s).drop (k.val + 1) := by
      conv_lhs => rw [hsp, List.drop_append, htl, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    have hbefore : (owedList s).take (k.val + 1) = (owedList s).take k.val ++ [item] := by
      rw [List.take_add_one, ← List.head?_drop, hafter]; rfl
    have hnv : next.val = k.val + 1 := by rw [Library.add_val step]; rfl
    rw [ih hs hlen, hnv, hbefore, hafter, List.filter_cons, Library.ok_inj stays]; simp
  | @drop s popped s' k item taken at_ hgoes pop _ ih =>
    obtain ⟨hs1, hlen1, _, _, hring, _⟩ := places_pop_owed_list hs hlen at_.here pop
    have hsp := places_owedAt_split hs hlen at_
    have hk : k.val < (owedList s).length := by rw [owedList_length]; exact at_.here
    have htl : ((owedList s).take k.val).length = k.val := by rw [List.length_take]; omega
    have hafter : (owedList s).drop k.val = item :: (owedList s).drop (k.val + 1) := by
      conv_lhs => rw [hsp, List.drop_append, htl, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [ih hs1 (by omega), hring, List.take_append_of_le_length (by omega), List.take_take,
      Nat.min_self, List.drop_append, htl, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append, hafter, List.filter_cons, Library.ok_inj hgoes]; simp

theorem places_drop_owed_arp_filter {l l' : PLink} {a : U32}
    (hs : l.owed_start.val < 8) (hlen : l.owed_len.val ≤ 8)
    (h : Link.drop_owed_arp Effect.Places.placesMem l a = ok l') :
    l' = { l with owed := l'.owed, owed_start := l'.owed_start, owed_len := l'.owed_len } ∧
    owedList l' = (owedList l).filter (fun item => !LinkEffect.claims a item) := by
  obtain ⟨ring, hread, hsweep⟩ := (LinkEffect.drop_owed_arp_effect Effect.Places.placesMem l a l').mp h
  change Array.Insts.CoreConvertAsRefSlice.as_ref l.owed = ok ring at hread
  rw [LinkLayerState.array_as_ref_eq] at hread; obtain rfl := Library.ok_inj hread
  have h8 : l.owed.to_slice.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, l.owed.property])
  rw [h8] at hsweep
  exact ⟨LinkEffect.sweep_frame hsweep, by simpa using places_sweep_owed_filter hsweep hs hlen⟩

theorem places_drop_owed_na_filter {l l' : PLink} {a : U128}
    (hs : l.owed_start.val < 8) (hlen : l.owed_len.val ≤ 8)
    (h : discovery.Link.drop_owed_na Effect.Places.placesMem l a = ok l') :
    l' = { l with owed := l'.owed, owed_start := l'.owed_start, owed_len := l'.owed_len } ∧
    owedList l' = (owedList l).filter (fun item => !LinkEffect.advertises a item) := by
  obtain ⟨ring, hread, hsweep⟩ := (LinkEffect.drop_owed_na_effect Effect.Places.placesMem l a l').mp h
  change Array.Insts.CoreConvertAsRefSlice.as_ref l.owed = ok ring at hread
  rw [LinkLayerState.array_as_ref_eq] at hread; obtain rfl := Library.ok_inj hread
  have h8 : l.owed.to_slice.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, l.owed.property])
  rw [h8] at hsweep
  exact ⟨LinkEffect.sweep_frame hsweep, by simpa using places_sweep_owed_filter hsweep hs hlen⟩

/-- `discovery::Link::resolve_owed_na` preserves `PlacesOwedInv p v` whenever the
new link address is backed by `BroadcastFreeReaches p v`. -/
theorem places_resolve_owed_na_preserves {R : Type} {p : Nat} {v : View R}
    {s s' : PLink} {now : U64} {dest : U128} {en : nd.Entry}
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hreach : en.reach ≠ .Incomplete →
      BroadcastFreeReaches p v (core.num.U128.to_be_bytes dest).val en.link.val)
    (howed : PlacesOwedInv p v s)
    (hrun : discovery.Link.resolve_owed_na Effect.Places.placesMem s now dest en = ok s') :
    PlacesOwedInv p v s' := by
  rcases (LinkEffect.resolve_owed_na_effect Effect.Places.placesMem s now dest en s').mp hrun with
    ⟨_, rfl⟩ | ⟨hnskip, ring, hread, hpass⟩
  · exact howed
  · have hni : en.reach ≠ .Incomplete := fun hc => hnskip (Or.inl hc)
    have hbr := hreach hni
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.owed = ok ring at hread
    rw [LinkLayerState.array_as_ref_eq] at hread; obtain rfl := Library.ok_inj hread
    have h8 : s.owed.to_slice.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
    rw [h8] at hpass
    have hind : ∀ {a b : PLink} {k : Usize},
        LinkEffect.ResolveOwed Effect.Places.placesMem now dest en.link 8#usize a k b →
        a.owed_start.val < 8 → a.owed_len.val ≤ 8 → PlacesOwedInv p v a → PlacesOwedInv p v b := by
      intro a b k hp
      induction hp with
      | past _ => exact fun _ _ h => h
      | other _ _ _ _ ih => exact ih
      | drop at_ _ _ pop _ ih =>
        intro ha hl ho
        obtain ⟨hs1, hlen1, _, _, _, hsub1⟩ := places_pop_owed_list ha hl at_.here pop
        obtain ⟨qs, hqsub, hf2⟩ := ho
        obtain ⟨qs1, hqs1, hf2_1⟩ := forall₂_sublist_left hf2 hsub1
        exact ih hs1 (by omega) ⟨qs1, (hqs1.map _).trans hqsub, hf2_1⟩
      | @write a b k next place out ring1 written put at_ here _ ringAt hmut hupd _ _ ih =>
        intro ha hl ho
        have hlen_a : a.owed.val.length = 8 := a.owed.property
        have hk_lt : k.val < a.owed_len.val := at_.here
        have hk8 : k.val < 8 := by omega
        obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec a.owed_start k 8#usize ha hk8
        have hpl_eq : place = p0 := Library.ok_inj (ringAt.symm.trans hp0)
        subst hpl_eq
        have h8v : (8#usize).val = 8 := rfl; rw [h8v] at hp0v
        have hp0lt : place.val < 8 := by rw [hp0v]; exact Nat.mod_lt _ (by decide)
        change Array.Insts.CoreConvertAsMutSlice.as_mut a.owed = ok (ring1, put) at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        obtain ⟨w0, hw0, hw0v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec a.owed.to_slice place (.Nd { out with «to» := en.link })
            (by simp [Slice.length, Array.val_to_slice, hlen_a]; exact hp0lt))
        have hw_eq : written = w0 := Library.ok_inj (hupd.symm.trans hw0)
        subst hw_eq
        have hset_val : (LinkLayerState.arrayMutBack a.owed written).val =
            a.owed.val.set ((a.owed_start.val + k.val) % 8) (.Nd { out with «to» := en.link }) := by
          have hwv : written.val = a.owed.val.set place.val (.Nd { out with «to» := en.link }) := by
            rw [hw0v, LinkLayerArp.slice_set_val, Array.val_to_slice]
          rw [LinkLayerState.arrayMutBack_val a.owed written (by rw [hwv, List.length_set, hlen_a]; rfl), hwv, hp0v]
        have hlist_set : owedList { a with owed := LinkLayerState.arrayMutBack a.owed written } =
            (owedList a).set k.val (.Nd { out with «to» := en.link }) := by
          rw [owedList_eq_ringElems, owedList_eq_ringElems]
          apply List.ext_getElem
          · simp [LinkLayerState.ringElems]
          · intro j hj1 hj2
            have hjlt : j < a.owed_len.val := by simpa [LinkLayerState.ringElems] using hj1
            simp only [LinkLayerState.ringElems, List.getElem_map, List.getElem_range, hset_val]
            by_cases hjk : j = k.val
            · subst hjk
              rw [List.getElem_set_self, LinkStationSend.getD_eq _ _ _ (by rw [List.length_set, hlen_a]; omega),
                List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hjk)]
              simp only [List.getElem_map, List.getElem_range]
              have hne_mod : (a.owed_start.val + k.val) % 8 ≠ (a.owed_start.val + j) % 8 := by omega
              rw [LinkStationSend.getD_eq _ _ _ (by rw [List.length_set, hlen_a]; omega),
                List.getElem_set_ne hne_mod, LinkStationSend.getD_eq _ _ _ (by rw [hlen_a]; omega)]
        have hsp := places_owedAt_split ha hl at_
        obtain ⟨qs, hqsub, hf2⟩ := ho
        have hqlen : qs.length = (owedList a).length := hf2.length_eq.symm
        have hmatch_k : ∀ q, qs[k.val]? = some q → OwedItemMatches p v (.Nd { out with «to» := en.link }) q := by
          intro q hq
          have hak : (owedList a)[k.val]? = some (.Nd out) := by
            rw [hsp, List.getElem?_append_right (by rw [List.length_take, owedList_length]; omega)]
            rw [List.length_take, owedList_length, Nat.min_eq_left (Nat.le_of_lt hk_lt), Nat.sub_self]; rfl
          have hrel_k := (List.forall₂_iff_get.mp hf2).2 k.val (by rw [owedList_length]; exact hk_lt) (by rw [hqlen, owedList_length]; exact hk_lt)
          simp only [List.get_eq_getElem] at hrel_k
          rw [List.getElem?_eq_getElem (by rw [owedList_length]; exact hk_lt)] at hak
          rw [List.getElem?_eq_getElem (by rw [hqlen, owedList_length]; exact hk_lt)] at hq
          rw [Option.some.inj hak, Option.some.inj hq] at hrel_k
          obtain ⟨r, s0, ov, tgt, bef, icmp, hh, hsrc, hopt, ht0, ht1, htm, hd0, hd1, hdm, hans, hcar, hty, hpt, hdst, _⟩ := hrel_k
          exact ⟨r, s0, ov, tgt, bef, icmp, hh, hsrc, hopt, ht0, ht1, htm, hd0, hd1, hdm, hans, hcar, hty, hpt, hdst, here ▸ hbr⟩
        have hf2' : List.Forall₂ (OwedItemMatches p v) ((owedList a).set k.val (.Nd { out with «to» := en.link })) qs := by
          rw [List.forall₂_iff_get]
          refine ⟨by rw [List.length_set, hqlen], fun j hj1 hj2 => ?_⟩
          simp only [List.get_eq_getElem]
          by_cases hjk : j = k.val
          · subst hjk; rw [List.getElem_set_self]
            exact hmatch_k _ (List.getElem?_eq_getElem hj2)
          · rw [List.getElem_set_ne (Ne.symm hjk)]
            simpa only [List.get_eq_getElem] using (List.forall₂_iff_get.mp hf2).2 j (by rw [List.length_set] at hj1; exact hj1) hj2
        exact ih ha hl ⟨qs, hqsub, hlist_set ▸ hf2'⟩
    exact hind hpass hs hlen howed

/-- Exact frame and `ns_unheld` update of `discovery::Link::forget6` on router `Places`. -/
theorem places_forget6_frame {s s' : PLink} {at_ : Usize} {row : nd.Neighbour6}
    (hget : s.nd.cache.val[at_.val]? = some row)
    (h : discovery.Link.forget6 Effect.Places.placesMem s at_ = ok s') :
    s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld } } ∧
    s'.nd.ns_unheld = LinkLayerState.noted s.nd.ns_unheld row := by
  unfold discovery.Link.forget6 at h
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨ev, hev, h⟩ := Library.bind_ok_inv h
  have hev_eq : ev = row := Option.some.inj ((places_slice_get_eq s.nd.cache hev).2.symm.trans hget)
  subst hev_eq
  obtain ⟨s1, hnote, h⟩ := Library.bind_ok_inv h
  unfold discovery.Link.note_ns_evicted at hnote
  obtain ⟨u, hu, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
  have hu_eq : u = LinkLayerState.noted s.nd.ns_unheld ev :=
    Library.ok_inj (hu.symm.trans (LinkLayerState.unheld_note_eq s.nd.ns_unheld ev))
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj h
  exact ⟨rfl, hu_eq⟩

/-! ## 2. Exact `Link::address4` and `discovery::Link::request` effects on `PLink` -/

private theorem places_place4_loop_spec (l : PLink) (addr : U32) (hlen : l.addresses_len.val ≤ 4) :
    ∀ (k : Nat) (at_ : Usize), l.addresses_len.val - at_.val = k → at_.val ≤ l.addresses_len.val →
      ∃ idx, Link.place4_loop l.addresses_len addr l.addresses.to_slice at_ = ok idx ∧
        at_.val ≤ idx.val ∧ idx.val ≤ l.addresses_len.val ∧
        (∀ j, at_.val ≤ j → j < idx.val → l.addresses.val[j]? ≠ some addr) ∧
        (idx.val < l.addresses_len.val → l.addresses.val[idx.val]? = some addr) := by
  intro k; induction k with
  | zero =>
    intro at_ hk hle
    exact ⟨l.addresses_len, by rw [Link.place4_loop.eq_1, ite_eq_right (by scalar_tac)],
      by omega, le_refl _, fun _ h1 h2 => by omega, fun h => by omega⟩
  | succ k ih =>
    intro at_ hk hle
    have h4 : l.addresses.val.length = 4 := l.addresses.property
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec l.addresses.to_slice at_ (by simp [Slice.length, Array.val_to_slice, h4]; omega))
    have hget : l.addresses.val[at_.val]? = some v := by
      rw [List.getElem?_eq_getElem (by omega)]; simp only [Array.val_to_slice] at hvv; rw [hvv]
    by_cases heq : v = addr
    · exact ⟨at_, by rw [Link.place4_loop.eq_1, ite_eq_left (by scalar_tac), hv, Std.bind_ok, ite_eq_left heq],
        le_refl _, hle, fun _ h1 h2 => by omega, fun _ => by rwa [heq] at hget⟩
    · obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨idx, hrun, hge, hle', hbef, hfnd⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, by rw [Link.place4_loop.eq_1, ite_eq_left (by scalar_tac), hv, Std.bind_ok, ite_eq_right heq, hat1, Std.bind_ok]; exact hrun,
        by omega, hle', fun j hj1 hj2 => ?_, hfnd⟩
      by_cases hj : j = at_.val
      · subst hj; rw [hget]; exact fun h => heq (Option.some.inj h)
      · exact hbef j (by scalar_tac) hj2

private theorem places_close_up_spec (len : Usize) (hlen : len.val ≤ 4) :
    ∀ (m : Nat) (places : Slice U32) (at_ : Usize),
      places.val.length = 4 → at_.val < len.val → len.val - 1 - at_.val = m →
      ∃ places', close_up places at_ len = ok places' ∧ places'.val.length = 4 ∧
        places'.val.take (len.val - 1) =
          places.val.take at_.val ++ (places.val.drop (at_.val + 1)).take (len.val - 1 - at_.val) := by
  intro m; induction m with
  | zero =>
    intro places at_ hpl hat hm
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    refine ⟨places, by rw [close_up, close_up_loop.eq_1, hat1, Std.bind_ok, ite_eq_right (by scalar_tac)], hpl, ?_⟩
    rw [show len.val - 1 = at_.val by omega, Nat.sub_self, List.take_zero, List.append_nil]
  | succ m ih =>
    intro places at_ hpl hat hm
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec places at1 (by simp [Slice.length, hpl]; scalar_tac))
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec places at_ v (by simp [Slice.length, hpl]; omega))
    have hpl1_val : pl1.val = places.val.set at_.val v := by rw [hpl1v, LinkLayerArp.slice_set_val]
    have hpl1_len : pl1.val.length = 4 := by rw [hpl1_val, List.length_set, hpl]
    obtain ⟨pl2, hpl2, hpl2_len, htake⟩ := ih pl1 at1 hpl1_len (by scalar_tac) (by scalar_tac)
    refine ⟨pl2, by rw [close_up, close_up_loop.eq_1, hat1, Std.bind_ok, ite_eq_left (by scalar_tac), hv, Std.bind_ok, hpl1, Std.bind_ok]; exact hpl2, hpl2_len, ?_⟩
    have ha1 : at1.val = at_.val + 1 := by scalar_tac
    rw [htake, hpl1_val, ha1, List.take_set, List.take_succ_eq_append_getElem (by omega),
      LinkLayerArp.list_take_append_set places.val at_.val _ v (by omega),
      List.drop_set_of_lt (by omega), List.append_assoc]
    congr 1
    have hdrop : places.val.drop (at_.val + 1) = v :: places.val.drop (at_.val + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), hvv]; congr 1; simp only [ha1]
    rw [hdrop, show len.val - 1 - at_.val = (len.val - 1 - (at_.val + 1)) + 1 by omega, List.take_succ_cons]; rfl

private theorem places_closed_up_erase {l : PLink} {a : U32} {idx : Usize}
    (hlen : l.addresses_len.val ≤ 4) (hbef : ∀ j < idx.val, l.addresses.val[j]? ≠ some a)
    (hfnd : l.addresses.val[idx.val]? = some a) (hbelow : idx.val < l.addresses_len.val) :
    ∃ moved, close_up l.addresses.to_slice idx l.addresses_len = ok moved ∧
      moved.val.length = 4 ∧
      moved.val.take (l.addresses_len.val - 1) = (l.addresses.val.take l.addresses_len.val).erase a ∧
      a ∈ l.addresses.val.take l.addresses_len.val := by
  have h4 : l.addresses.val.length = 4 := l.addresses.property
  have hhere : l.addresses.val[idx.val]'(by omega) = a := by
    rw [List.getElem?_eq_getElem (by omega)] at hfnd; exact Option.some.inj hfnd
  have hsplit : l.addresses.val.take l.addresses_len.val = l.addresses.val.take idx.val ++
      a :: (l.addresses.val.drop (idx.val + 1)).take (l.addresses_len.val - 1 - idx.val) := by
    have hp := List.take_add (i := idx.val) (j := l.addresses_len.val - idx.val) (l := l.addresses.val)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hbelow)] at hp
    rw [hp, List.drop_eq_getElem_cons (by omega), hhere,
      show l.addresses_len.val - idx.val = (l.addresses_len.val - 1 - idx.val) + 1 by omega, List.take_succ_cons]
  have hfirst : a ∉ l.addresses.val.take idx.val := fun hm => by
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
    have hjlt : j < idx.val := by rw [List.length_take] at hj; omega
    exact hbef j hjlt (by rw [List.getElem?_eq_getElem (by omega), ← hget, List.getElem_take])
  obtain ⟨moved, hcu, hmlen, htake⟩ := places_close_up_spec l.addresses_len hlen
    (l.addresses_len.val - 1 - idx.val) l.addresses.to_slice idx (by simp [h4]) hbelow rfl
  refine ⟨moved, hcu, hmlen, ?_, by rw [hsplit]; simp⟩
  rw [htake, hsplit, List.erase_append_right _ hfirst, List.erase_cons_head, Array.val_to_slice]

theorem places_address4_spec {l l' : PLink} {rq : fictionet_interface_packets.Address4Request}
    (hlen : l.addresses_len.val ≤ 4) (hs : l.owed_start.val < 8) (hol : l.owed_len.val ≤ 8)
    (h : Link.address4 Effect.Places.placesMem l rq = ok l') :
    l' = { l with addresses := l'.addresses, addresses_len := l'.addresses_len, arp_due := l'.arp_due,
                  owed := l'.owed, owed_start := l'.owed_start, owed_len := l'.owed_len } ∧
    l'.addresses.val.take l'.addresses_len.val = LinkEffect.heldAfter (l.addresses.val.take l.addresses_len.val) rq ∧
    owedList l' = LinkEffect.owedAfter (owedList l) rq := by
  have h4 : l.addresses.val.length = 4 := l.addresses.property
  have htake_len : (l.addresses.val.take l.addresses_len.val).length = l.addresses_len.val := by
    rw [List.length_take, h4, Nat.min_eq_left hlen]
  cases rq with
  | Install a =>
    have howed : owedList l' = owedList l := by
      have hifr := LinkEffect.install4_frame Effect.Places.placesMem h
      unfold owedList; rw [show l'.owed = l.owed by rw [hifr], show l'.owed_start = l.owed_start by rw [hifr],
        show l'.owed_len = l.owed_len by rw [hifr]]
    refine ⟨LinkEffect.address4_frame Effect.Places.placesMem h, ?_, howed⟩
    obtain ⟨idx, hpl, _, hle, hbef, hfnd⟩ := places_place4_loop_spec l a hlen l.addresses_len.val 0#usize (by simp) (Nat.zero_le _)
    have hp4 : Link.place4 Effect.Places.placesMem l a = ok idx := by
      unfold Link.place4
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.addresses) _ = _
      rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]; exact hpl
    unfold Link.address4 at h; dsimp only at h; rw [hp4, Std.bind_ok] at h
    change Std.bind (Array.Insts.CoreConvertAsMutSlice.as_mut l.addresses) _ = _ at h
    rw [LinkLayerState.array_as_mut_eq, Std.bind_ok] at h
    simp only [Std.uncurry_apply_pair] at h
    by_cases hlt : idx < l.addresses_len
    · rw [ite_eq_left hlt] at h
      obtain ⟨moved, hcu, hmlen, herase, hmem⟩ := places_closed_up_erase hlen (fun j hj => hbef j (Nat.zero_le _) hj) (hfnd hlt) hlt
      rw [hcu, Std.bind_ok] at h
      obtain ⟨last, hsub, hlastv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := l.addresses_len) (y := 1#usize) (by scalar_tac))
      rw [hsub, Std.bind_ok] at h
      obtain ⟨tab, hupd, htabv⟩ := LinkStationSend.ok_of_spec (Slice.update_spec moved last a (by simp [Slice.length, hmlen]; scalar_tac))
      rw [hupd, Std.bind_ok] at h; obtain rfl := Library.ok_inj h
      rw [LinkEffect.heldAfter, ite_eq_left hmem, ← herase]
      have htab_val : tab.val = moved.val.set last.val a := by rw [htabv, LinkLayerArp.slice_set_val]
      have hpos : 0 < l.addresses_len.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hlast_eq : last.val = l.addresses_len.val - 1 := by scalar_tac
      change (LinkLayerState.arrayMutBack l.addresses tab).val.take l.addresses_len.val = _
      rw [LinkLayerState.arrayMutBack_val l.addresses tab (by rw [htab_val, List.length_set, hmlen]; rfl),
        htab_val, show l.addresses_len.val = last.val + 1 by omega, List.take_set,
        List.take_succ_eq_append_getElem (by rw [hmlen]; omega),
        LinkLayerArp.list_take_append_set moved.val last.val _ a (by rw [hmlen]; omega),
        Nat.add_sub_cancel, hlast_eq]
    · rw [ite_eq_right hlt] at h
      have hnotmem : a ∉ l.addresses.val.take l.addresses_len.val := fun hm => by
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
        have hjlt : j < l.addresses_len.val := by rw [← htake_len]; exact hj
        exact hbef j (Nat.zero_le _) (by scalar_tac) (by rw [List.getElem?_eq_getElem (by omega), ← hget, List.getElem_take])
      have hslen : Slice.len l.addresses.to_slice = 4#usize := UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, h4])
      rw [hslen] at h
      by_cases hroom : l.addresses_len < 4#usize
      · rw [ite_eq_left hroom] at h
        obtain ⟨tab, hupd, htabv⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec l.addresses.to_slice l.addresses_len a (by simp [Slice.length, Array.val_to_slice, h4]; scalar_tac))
        obtain ⟨more, hadd, hmorev⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := l.addresses_len) (y := 1#usize) (by scalar_tac))
        rw [hupd, Std.bind_ok, hadd, Std.bind_ok] at h
        obtain ⟨_, rfl⟩ := LinkLayerArp.rearm_arp_frame Effect.Places.placesMem h
        rw [LinkEffect.heldAfter, ite_eq_right hnotmem, ite_eq_right (by rw [htake_len]; scalar_tac)]
        have htab_val : tab.val = l.addresses.val.set l.addresses_len.val a := by rw [htabv, LinkLayerArp.slice_set_val, Array.val_to_slice]
        have hroom_lt : l.addresses_len.val < 4 := hroom
        have hmore_eq : more.val = l.addresses_len.val + 1 := by scalar_tac
        change (LinkLayerState.arrayMutBack l.addresses tab).val.take more.val = _
        rw [LinkLayerState.arrayMutBack_val l.addresses tab (by rw [htab_val, List.length_set, h4]; rfl),
          htab_val, hmore_eq, List.take_set, List.take_succ_eq_append_getElem (by omega),
          LinkLayerArp.list_take_append_set l.addresses.val l.addresses_len.val _ a (by omega)]
      · rw [ite_eq_right hroom] at h; obtain rfl := Library.ok_inj h
        rw [LinkEffect.heldAfter, ite_eq_right hnotmem, ite_eq_left (by rw [htake_len]; scalar_tac)]
        change (LinkLayerState.arrayMutBack l.addresses l.addresses.to_slice).val.take l.addresses_len.val = _
        rw [LinkLayerState.arrayMutBack_val l.addresses l.addresses.to_slice (by simp [Array.val_to_slice, h4]), Array.val_to_slice]
  | Withdraw a =>
    refine ⟨LinkEffect.address4_frame Effect.Places.placesMem h, ?_⟩
    unfold Link.address4 Link.withdraw4 at h
    obtain ⟨s1, hdrop, h⟩ := Library.bind_ok_inv h
    obtain ⟨hs1_fr, hs1_owed⟩ := places_drop_owed_arp_filter hs hol hdrop
    have hs1_a : s1.addresses = l.addresses := by rw [hs1_fr]
    have hs1_al : s1.addresses_len = l.addresses_len := by rw [hs1_fr]
    clear hs1_fr
    obtain ⟨idx, hpl, _, hle, hbef, hfnd⟩ := places_place4_loop_spec l a hlen l.addresses_len.val 0#usize (by simp) (Nat.zero_le _)
    have hp4 : Link.place4 Effect.Places.placesMem s1 a = ok idx := by
      unfold Link.place4; rw [hs1_a, hs1_al]
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.addresses) _ = _
      rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]; exact hpl
    rw [hp4, Std.bind_ok, hs1_al] at h
    by_cases habs : idx = l.addresses_len
    · rw [ite_eq_left habs] at h; obtain rfl := Library.ok_inj h
      have hnotmem : a ∉ l.addresses.val.take l.addresses_len.val := fun hm => by
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
        have hjlt : j < l.addresses_len.val := by rw [← htake_len]; exact hj
        exact hbef j (Nat.zero_le _) (by rw [habs]; exact hjlt) (by rw [List.getElem?_eq_getElem (by omega), ← hget, List.getElem_take])
      refine ⟨?_, hs1_owed⟩
      rw [hs1_a, hs1_al, LinkEffect.heldAfter, List.erase_of_not_mem hnotmem]
    · rw [ite_eq_right habs] at h
      have hbelow : idx.val < l.addresses_len.val := Nat.lt_of_le_of_ne hle (fun e => habs (UScalar.eq_of_val_eq e))
      rw [hs1_a] at h
      change Std.bind (Array.Insts.CoreConvertAsMutSlice.as_mut l.addresses) _ = _ at h
      rw [LinkLayerState.array_as_mut_eq, Std.bind_ok] at h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨moved, hcu, hmlen, herase, _⟩ := places_closed_up_erase hlen (fun j hj => hbef j (Nat.zero_le _) hj) (hfnd hbelow) hbelow
      rw [hcu, Std.bind_ok] at h
      obtain ⟨few, hsub, hfewv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := l.addresses_len) (y := 1#usize) (by scalar_tac))
      rw [hsub, Std.bind_ok] at h
      obtain ⟨tab, hupd, htabv⟩ := LinkStationSend.ok_of_spec (Slice.update_spec moved few 0#u32 (by simp [Slice.length, hmlen]; scalar_tac))
      rw [hupd, Std.bind_ok] at h
      obtain ⟨_, rfl⟩ := LinkLayerArp.rearm_arp_frame Effect.Places.placesMem h
      have htab_val : tab.val = moved.val.set few.val 0#u32 := by rw [htabv, LinkLayerArp.slice_set_val]
      have hfew_eq : few.val = l.addresses_len.val - 1 := by scalar_tac
      refine ⟨?_, hs1_owed⟩
      change (LinkLayerState.arrayMutBack l.addresses tab).val.take few.val = _
      rw [LinkLayerState.arrayMutBack_val l.addresses tab (by rw [htab_val, List.length_set, hmlen]; rfl),
        htab_val, hfew_eq, List.take_set_of_le (le_refl _), herase]; rfl

private theorem places_withdraw_own_loop_spec (len : Usize) (hlen : len.val ≤ 8) :
    ∀ (m : Nat) (arr : Std.Array nd.Own 8#usize) (at_ : Usize),
      at_.val < len.val → len.val - 1 - at_.val = m →
      ∃ arr', discovery.Link.withdraw_own_loop Effect.Places.placesMem arr len at_ = ok arr' ∧
        arr'.val.take (len.val - 1) =
          arr.val.take at_.val ++ (arr.val.drop (at_.val + 1)).take (len.val - 1 - at_.val) := by
  intro m; induction m with
  | zero =>
    intro arr at_ hat hm
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    refine ⟨arr, by rw [discovery.Link.withdraw_own_loop.eq_1, hat1, Std.bind_ok, ite_eq_right (by scalar_tac)], ?_⟩
    rw [show len.val - 1 = at_.val by omega, Nat.sub_self, List.take_zero, List.append_nil]
  | succ m ih =>
    intro arr at_ hat hm
    have h8 : arr.val.length = 8 := arr.property
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec arr.to_slice at1 (by simp [Slice.length, Array.val_to_slice, h8]; scalar_tac))
    obtain ⟨s2, hs2, hs2v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec arr.to_slice at_ v (by simp [Slice.length, Array.val_to_slice, h8]; omega))
    let arr1 := LinkLayerState.arrayMutBack arr s2
    have harr1_val : arr1.val = arr.val.set at_.val v := by
      have hs2_val : s2.val = arr.val.set at_.val v := by rw [hs2v, LinkLayerArp.slice_set_val, Array.val_to_slice]
      rw [LinkLayerState.arrayMutBack_val arr s2 (by rw [hs2_val, List.length_set, h8]; rfl), hs2_val]
    obtain ⟨arr2, hrun2, htake2⟩ := ih arr1 at1 (by scalar_tac) (by scalar_tac)
    refine ⟨arr2, ?_, ?_⟩
    · rw [discovery.Link.withdraw_own_loop.eq_1, hat1, Std.bind_ok, ite_eq_left (by scalar_tac)]
      change (do let s ← Array.Insts.CoreConvertAsRefSlice.as_ref arr
                 let next ← Slice.index_usize s at1
                 let (s1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut arr
                 let s2 ← Slice.update s1 at_ next
                 discovery.Link.withdraw_own_loop Effect.Places.placesMem (back s2) len at1) = ok arr2
      rw [LinkLayerState.array_as_ref_eq, Std.bind_ok, hv, Std.bind_ok, LinkLayerState.array_as_mut_eq, Std.bind_ok]
      simp only [Std.uncurry_apply_pair]; rw [hs2, Std.bind_ok]; exact hrun2
    · have ha1 : at1.val = at_.val + 1 := by scalar_tac
      rw [htake2, harr1_val, ha1, List.take_set, List.take_succ_eq_append_getElem (by omega),
        LinkLayerArp.list_take_append_set arr.val at_.val _ v (by omega),
        List.drop_set_of_lt (by omega), List.append_assoc]
      congr 1
      have hdrop : arr.val.drop (at_.val + 1) = v :: arr.val.drop (at_.val + 2) := by
        rw [List.drop_eq_getElem_cons (by omega)]; simp only [Array.val_to_slice, ha1] at hvv; rw [hvv]
      rw [hdrop, show len.val - 1 - at_.val = (len.val - 1 - (at_.val + 1)) + 1 by omega, List.take_succ_cons]; rfl

theorem places_withdraw_own_spec {l l' : PLink} {addr : U128}
    (hlen : l.nd.own_len.val ≤ 8)
    (hnodup : ((l.nd.own.val.take l.nd.own_len.val).map nd.Own.address).Nodup)
    (h : discovery.Link.withdraw_own Effect.Places.placesMem l addr = ok l') :
    l' = { l with nd := { l.nd with own := l'.nd.own, own_len := l'.nd.own_len, generation := l'.nd.generation }, due := l'.due } ∧
    l'.nd.own.val.take l'.nd.own_len.val =
      (l.nd.own.val.take l.nd.own_len.val).filter (fun o => o.address != addr) := by
  obtain ⟨owned, howned, hol⟩ := Top.places_nd_owned_ok l.nd hlen
  obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hlen howned
  obtain ⟨idx, hpost⟩ := LinkLayerNdCore.own_place_in_loop_spec owned addr owned.length 0#usize (by scalar_tac) (by scalar_tac)
  have hop : nd.Nd.own_place Effect.Places.placesMem l.nd addr = ok idx := by
    unfold nd.Nd.own_place nd.own_place_in; rw [howned, Std.bind_ok]; exact hpost.run
  unfold discovery.Link.withdraw_own at h; rw [hop, Std.bind_ok] at h
  have h8 : l.nd.own.val.length = 8 := l.nd.own.property
  by_cases habs : idx = l.nd.own_len
  · rw [ite_eq_left habs] at h; obtain rfl := Library.ok_inj h
    refine ⟨rfl, (List.filter_eq_self.mpr fun o ho => ?_).symm⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
    have hjlt : j < l.nd.own_len.val := by rw [List.length_take, h8] at hj; omega
    rw [List.getElem_take] at hget
    refine bne_iff_ne.mpr fun heq => hpost.none_between j (Nat.zero_le _) (by rw [habs]; exact hjlt) ?_
    rw [hoget j hjlt, List.getElem?_eq_getElem (by omega), hget, Option.map_some, heq]
  · rw [ite_eq_right habs] at h
    have hidx_le : idx.val ≤ l.nd.own_len.val := by have := hpost.idx_le; simpa [Slice.length, holen] using this
    have hbelow : idx.val < l.nd.own_len.val := Nat.lt_of_le_of_ne hidx_le (fun e => habs (UScalar.eq_of_val_eq e))
    obtain ⟨t, ht, htake⟩ := places_withdraw_own_loop_spec l.nd.own_len hlen (l.nd.own_len.val - 1 - idx.val) l.nd.own idx hbelow rfl
    rw [ht, Std.bind_ok] at h
    obtain ⟨few, hsub, hfewv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := l.nd.own_len) (y := 1#usize) (by scalar_tac))
    rw [hsub, Std.bind_ok] at h
    change (do let (s, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut t
               let s1 ← Slice.update s few nd.NO_OWN
               let i1 ← lift (core.num.U64.wrapping_add l.nd.generation 1#u64)
               let i2 ← discovery.Link.next_due Effect.Places.placesMem
                 { l with nd := { l.nd with own := back s1, own_len := few, generation := i1 } }
               ok { l with nd := { l.nd with own := back s1, own_len := few, generation := i1 }, due := i2 }) = ok l' at h
    rw [LinkLayerState.array_as_mut_eq, Std.bind_ok] at h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨s1, hs1, hs1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec t.to_slice few nd.NO_OWN (by simp [Slice.length, Array.val_to_slice, t.property]; scalar_tac))
    rw [hs1, Std.bind_ok, Std.lift, Std.bind_ok] at h
    obtain ⟨i2, _, hok⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj hok
    refine ⟨rfl, ?_⟩
    have hs1_val : s1.val = t.val.set few.val nd.NO_OWN := by rw [hs1v, LinkLayerArp.slice_set_val, Array.val_to_slice]
    have hfew_eq : few.val = l.nd.own_len.val - 1 := by scalar_tac
    have hown_val : (LinkLayerState.arrayMutBack t s1).val.take few.val =
        l.nd.own.val.take idx.val ++ (l.nd.own.val.drop (idx.val + 1)).take (l.nd.own_len.val - 1 - idx.val) := by
      rw [LinkLayerState.arrayMutBack_val t s1 (by rw [hs1_val, List.length_set, t.property]),
        hs1_val, hfew_eq, List.take_set_of_le (le_refl _), htake]
    change (LinkLayerState.arrayMutBack t s1).val.take few.val = _
    rw [hown_val]
    obtain ⟨o0, ho0, ho0a⟩ := hpost.found (by simpa [Slice.length, holen] using hbelow)
    rw [hoget idx.val hbelow, List.getElem?_eq_getElem (by omega)] at ho0
    have hhere : l.nd.own.val[idx.val]'(by omega) = o0 := Option.some.inj ho0
    have hsplit : l.nd.own.val.take l.nd.own_len.val = l.nd.own.val.take idx.val ++
        o0 :: (l.nd.own.val.drop (idx.val + 1)).take (l.nd.own_len.val - 1 - idx.val) := by
      have hp := List.take_add (i := idx.val) (j := l.nd.own_len.val - idx.val) (l := l.nd.own.val)
      rw [Nat.add_sub_of_le (Nat.le_of_lt hbelow)] at hp
      rw [hp, List.drop_eq_getElem_cons (by omega), hhere,
        show l.nd.own_len.val - idx.val = (l.nd.own_len.val - 1 - idx.val) + 1 by omega, List.take_succ_cons]
    rw [hsplit] at hnodup ⊢
    rw [List.map_append, List.map_cons, List.nodup_append] at hnodup
    obtain ⟨_, hnd_cons, hdisj⟩ := hnodup
    rw [List.nodup_cons] at hnd_cons
    rw [List.filter_append, List.filter_cons, show (o0.address != addr) = false by simp [ho0a]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hf1 : (l.nd.own.val.take idx.val).filter (fun o => o.address != addr) = l.nd.own.val.take idx.val :=
      List.filter_eq_self.mpr fun o ho => bne_iff_ne.mpr fun heq =>
        hdisj o.address (List.mem_map_of_mem ho) addr (by rw [← ho0a]; exact List.mem_cons_self ..) heq
    have hf2 : ((l.nd.own.val.drop (idx.val + 1)).take (l.nd.own_len.val - 1 - idx.val)).filter (fun o => o.address != addr) =
        (l.nd.own.val.drop (idx.val + 1)).take (l.nd.own_len.val - 1 - idx.val) :=
      List.filter_eq_self.mpr fun o ho => bne_iff_ne.mpr fun heq =>
        hnd_cons.1 (by rw [ho0a, ← heq]; exact List.mem_map_of_mem ho)
    rw [hf1, hf2]

theorem places_request_withdraw_spec {l l' : PLink} {now : U64} {addr : U128}
    (hinv : PlacesLinkInv l) (hnodup : ((l.nd.own.val.take l.nd.own_len.val).map nd.Own.address).Nodup)
    (h : discovery.Link.request Effect.Places.placesMem l now (.Withdraw addr) = ok l') :
    l' = { l with nd := { l.nd with own := l'.nd.own, own_len := l'.nd.own_len, generation := l'.nd.generation },
                  owed := l'.owed, owed_start := l'.owed_start, owed_len := l'.owed_len, due := l'.due } ∧
    l'.nd.own.val.take l'.nd.own_len.val =
      (l.nd.own.val.take l.nd.own_len.val).filter (fun o => o.address != addr) ∧
    owedList l' = (owedList l).filter (fun item => !LinkEffect.advertises addr item) := by
  unfold discovery.Link.request discovery.Link.withdraw at h
  obtain ⟨s1, hdrop, hwd⟩ := Library.bind_ok_inv h
  obtain ⟨hs1_fr, hs1_owed⟩ := places_drop_owed_na_filter hinv.owed_start_lt hinv.owed_len_le hdrop
  have hs1_nd : s1.nd = l.nd := by rw [hs1_fr]
  obtain ⟨hwd_fr, hwd_rows⟩ := places_withdraw_own_spec (by rw [hs1_nd]; exact hinv.own_len_le)
    (by rw [hs1_nd]; exact hnodup) hwd
  refine ⟨?_, by rw [hwd_rows, hs1_nd], ?_⟩
  · rw [hwd_fr]; dsimp only; rw [hs1_fr]
  · have : owedList l' = owedList s1 := by
      unfold owedList; rw [show l'.owed = s1.owed by rw [hwd_fr],
        show l'.owed_start = s1.owed_start by rw [hwd_fr], show l'.owed_len = s1.owed_len by rw [hwd_fr]]
    exact this.trans hs1_owed

/-- Preserved static link fields during Ethernet `Used::replace` (everything outside
`addresses`, `addresses_len`, `arp_due`, `nd.{own,own_len,generation,nonces}`, `owed*`, `owed_up*`, `due`, `now`). -/
structure PlacesReplaceBase (l0 l : PLink) : Prop where
  medium : l.medium = .Ethernet
  address : l.address = l0.address
  device_mtu : l.device_mtu = l0.device_mtu
  nd_link_mtu : l.nd.link_mtu = l0.nd.link_mtu
  nd_cache : l.nd.cache = l0.nd.cache
  nd_ns_unheld : l.nd.ns_unheld = l0.nd.ns_unheld
  nd_retrans_ms : l.nd.retrans_ms = l0.nd.retrans_ms
  unreachable_ms : l.unreachable_ms = l0.unreachable_ms
  neighbours : l.neighbours = l0.neighbours
  neighbours_used : l.neighbours_used = l0.neighbours_used
  neighbour_hint : l.neighbour_hint = l0.neighbour_hint
  ipv4_broadcasts : l.ipv4_broadcasts = l0.ipv4_broadcasts
  broadcasts_len : l.broadcasts_len = l0.broadcasts_len
  receive_limit : l.receive_limit = l0.receive_limit
  now_ge : l0.now.val ≤ l.now.val

theorem PlacesReplaceBase.refl {l : PLink} (heth : l.medium = .Ethernet) : PlacesReplaceBase l l :=
  ⟨heth, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩

theorem PlacesReplaceBase.trans {a b c : PLink} (h1 : PlacesReplaceBase a b) (h2 : PlacesReplaceBase b c) :
    PlacesReplaceBase a c :=
  ⟨h2.medium, h2.address.trans h1.address, h2.device_mtu.trans h1.device_mtu,
   h2.nd_link_mtu.trans h1.nd_link_mtu, h2.nd_cache.trans h1.nd_cache,
   h2.nd_ns_unheld.trans h1.nd_ns_unheld, h2.nd_retrans_ms.trans h1.nd_retrans_ms,
   h2.unreachable_ms.trans h1.unreachable_ms, h2.neighbours.trans h1.neighbours,
   h2.neighbours_used.trans h1.neighbours_used,
   h2.neighbour_hint.trans h1.neighbour_hint, h2.ipv4_broadcasts.trans h1.ipv4_broadcasts,
   h2.broadcasts_len.trans h1.broadcasts_len, h2.receive_limit.trans h1.receive_limit, Nat.le_trans h1.now_ge h2.now_ge⟩

theorem PlacesReplaceBase.advance {l : PLink} (heth : l.medium = .Ethernet) (now : U64) :
    PlacesReplaceBase l (LinkEffect.advancedLink l now) :=
  ⟨heth, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
    change l.now.val ≤ (LinkEffect.advancedNow l.now now).val; rw [LinkEffect.advancedNow_val]; omega⟩

theorem places_request_install_spec {l l' : PLink} {now : U64} {addr : U128} {anycast : Bool}
    (heth : l.medium = .Ethernet) (hinv : PlacesLinkInv l) (hextra : Top.ExtraSettleInv l)
    (hnodup : ((l.nd.own.val.take l.nd.own_len.val).map nd.Own.address).Nodup)
    (h : discovery.Link.request Effect.Places.placesMem l now (.Install addr anycast none none) = ok l') :
    PlacesReplaceBase l l' ∧
    l'.now = l.now ∧
    l'.addresses = l.addresses ∧ l'.addresses_len = l.addresses_len ∧
    (owedList l').Sublist (owedList l) ∧
    ((l.device_mtu.val < 1280 ∨ addr = 0#u128 ∨ addr = 1#u128 ∨
        (core.num.U128.to_be_bytes addr).val.getD 0 0#u8 = 255#u8) ∧
      l'.nd.own.val.take l'.nd.own_len.val = l.nd.own.val.take l.nd.own_len.val ∨
     ((l.nd.own.val.take l.nd.own_len.val).filter (fun o => o.address != addr)).length = 8 ∧
      l'.nd.own.val.take l'.nd.own_len.val = (l.nd.own.val.take l.nd.own_len.val).filter (fun o => o.address != addr) ∨
     ∃ row, row.address = addr ∧ row.anycast = anycast ∧
       row.address ≠ 0#u128 ∧ row.address ≠ 1#u128 ∧
       (core.num.U128.to_be_bytes row.address).val.getD 0 0#u8 ≠ 255#u8 ∧
       (anycast = false → row.state = .Tentative ∧ row.dad.sent = 0#u32 ∧ row.nonce.val < 2 ^ 48) ∧
       (anycast = true → row.state = .Assigned) ∧
       l'.nd.own.val.take l'.nd.own_len.val =
         (l.nd.own.val.take l.nd.own_len.val).filter (fun o => o.address != addr) ++ [row]) := by
  unfold discovery.Link.request at h
  simp only [core.option.Option.is_some, Option.isSome, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  unfold discovery.Link.install at h
  obtain ⟨bdis, hbdis, h⟩ := Library.bind_ok_inv h; obtain ⟨bm, hbm, h⟩ := Library.bind_ok_inv h
  split at h
  · rename_i hguard
    obtain rfl := Library.ok_inj h
    have hdisj : l.device_mtu.val < 1280 ∨ addr = 0#u128 ∨ addr = 1#u128 ∨
        (core.num.U128.to_be_bytes addr).val.getD 0 0#u8 = 255#u8 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard
      rcases hguard with ((hd | h0) | h1) | hmc
      · left; unfold Link.ipv6_disabled at hbdis; rw [hd] at hbdis
        have hlt : l.device_mtu < nd.MIN_LINK_MTU := of_decide_eq_true (Library.ok_inj hbdis)
        have h1280 : nd.MIN_LINK_MTU.val = 1280 := by rw [LinkEffect.min_link_mtu_eq]; rfl
        have : l.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; omega
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (Or.inl h1))
      · right; right; right
        obtain ⟨hrun, _⟩ := LinkLayerNdCore.is_multicast_spec addr
        have h255 : addr.val / 2 ^ 120 = 255 :=
          of_decide_eq_true (Library.ok_inj (hrun.symm.trans (hmc ▸ hbm)))
        rw [CodecMeaning.u128_to_be_bytes]
        apply UScalar.eq_of_val_eq
        have hbyte0 : ((Wire.beBytes 16 addr.val).getD 0 0#u8).val = (addr.val / 2 ^ 120) % 256 := by
          simp [Wire.beBytes, Wire.byte]; exact BitVec.toNat_ofNat _ 8
        rw [hbyte0, h255]; rfl
    exact ⟨PlacesReplaceBase.refl heth, rfl, rfl, rfl, .refl _, Or.inl ⟨hdisj, rfl⟩⟩
  · rename_i hguard
    have haddr_valid : addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧
        (core.num.U128.to_be_bytes addr).val.getD 0 0#u8 ≠ 255#u8 := by
      have hne0 : addr ≠ 0#u128 := fun h0 => hguard (by simp [h0])
      have hne1 : addr ≠ 1#u128 := fun h1 => hguard (by simp [h1])
      have hbmf : bm = false := by cases bm with | true => exact absurd (by simp) hguard | false => rfl
      have hnmc : (core.num.U128.to_be_bytes addr).val.getD 0 0#u8 ≠ 255#u8 := by
        obtain ⟨hrun, _⟩ := LinkLayerNdCore.is_multicast_spec addr
        have hnot : addr.val / 2 ^ 120 ≠ 255 :=
          of_decide_eq_false (Library.ok_inj (hrun.symm.trans (hbmf ▸ hbm)))
        have hbe : (core.num.U128.to_be_bytes addr).val = Wire.beBytes 16 addr.val :=
          CodecMeaning.u128_to_be_bytes addr
        intro h255; rw [hbe] at h255
        have hbyte0 : ((Wire.beBytes 16 addr.val).getD 0 0#u8).val = (addr.val / 2 ^ 120) % 256 := by
          simp [Wire.beBytes, Wire.byte]; exact BitVec.toNat_ofNat _ 8
        have hlt : addr.val < 2 ^ 128 := addr.hBounds
        have h255v : ((Wire.beBytes 16 addr.val).getD 0 0#u8).val = 255 := congrArg UScalar.val h255
        omega
      exact ⟨hne0, hne1, hnmc⟩
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨keep_na, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have hs1_base : s1 = { l with owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len } ∧
        (owedList s1).Sublist (owedList l) ∧ s1.nd = l.nd := by
      cases keep_na with
      | true => simp only [↓reduceIte] at hs1; obtain rfl := Library.ok_inj hs1; exact ⟨rfl, .refl _, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        obtain ⟨hfr, hfilt⟩ := places_drop_owed_na_filter hinv.owed_start_lt hinv.owed_len_le hs1
        exact ⟨hfr, hfilt ▸ List.filter_sublist, by rw [hfr]⟩
    obtain ⟨s2, hwd, h⟩ := Library.bind_ok_inv h
    obtain ⟨hs2_fr, hs2_rows⟩ := places_withdraw_own_spec (by rw [hs1_base.2.2]; exact hinv.own_len_le)
      (by rw [hs1_base.2.2]; exact hnodup) hwd
    have hs2_now : s2.now = l.now := by rw [hs2_fr]; dsimp only; rw [hs1_base.1]
    have hs2_base : PlacesReplaceBase l s2 ∧ s2.addresses = l.addresses ∧ s2.addresses_len = l.addresses_len ∧
        (owedList s2).Sublist (owedList l) := by
      have hs1_med : s1.medium = .Ethernet := by rw [hs1_base.1]; exact heth
      have h1 : PlacesReplaceBase l s1 :=
        ⟨hs1_med, by rw [hs1_base.1], by rw [hs1_base.1], by rw [hs1_base.1], by rw [hs1_base.1],
         by rw [hs1_base.1], by rw [hs1_base.1], by rw [hs1_base.1], by rw [hs1_base.1],
         by rw [hs1_base.1], by rw [hs1_base.1], by rw [hs1_base.1], by rw [hs1_base.1],
         by rw [hs1_base.1], by rw [hs1_base.1]⟩
      have h2 : PlacesReplaceBase s1 s2 :=
        ⟨by rw [hs2_fr]; exact hs1_med, by rw [hs2_fr], by rw [hs2_fr], by rw [hs2_fr], by rw [hs2_fr],
         by rw [hs2_fr], by rw [hs2_fr], by rw [hs2_fr], by rw [hs2_fr], by rw [hs2_fr],
         by rw [hs2_fr], by rw [hs2_fr], by rw [hs2_fr], by rw [hs2_fr], by rw [hs2_fr]⟩
      have how : owedList s2 = owedList s1 := by
        unfold owedList; rw [show s2.owed = s1.owed by rw [hs2_fr],
          show s2.owed_start = s1.owed_start by rw [hs2_fr], show s2.owed_len = s1.owed_len by rw [hs2_fr]]
      exact ⟨h1.trans h2, by rw [hs2_fr]; dsimp only; rw [hs1_base.1], by rw [hs2_fr]; dsimp only; rw [hs1_base.1],
        how ▸ hs1_base.2.1⟩
    rw [hs1_base.2.2] at hs2_rows
    obtain ⟨cap, hcap, h⟩ := Library.bind_ok_inv h
    have hcap8 : cap = 8#usize := by
      unfold nd.Nd.own_capacity at hcap
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s2.nd.own) _ = _ at hcap
      rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hcap
      obtain rfl := Library.ok_inj hcap
      exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s2.nd.own.property])
    by_cases hfull : s2.nd.own_len = cap
    · rw [ite_eq_left hfull] at h; obtain rfl := Library.ok_inj h
      have hlen8 : ((l.nd.own.val.take l.nd.own_len.val).filter (fun o => o.address != addr)).length = 8 := by
        rw [← hs2_rows, List.length_take, s2.nd.own.property, hfull, hcap8]; rfl
      exact ⟨hs2_base.1, hs2_now, hs2_base.2.1, hs2_base.2.2.1, hs2_base.2.2.2, Or.inr (Or.inl ⟨hlen8, hs2_rows⟩)⟩
    · rw [ite_eq_right hfull] at h
      have hs2_med : s2.medium = .Ethernet := hs2_base.1.medium
      have hs2_en : s2.nd.enabled = .Yes := by rw [hs2_fr]; dsimp only; rw [hs1_base.2.2]; exact hextra.enabled_yes
      have hs2_dad : s2.nd.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS := by
        rw [hs2_fr]; dsimp only; rw [hs1_base.2.2]; exact hextra.dad_transmits_eq
      obtain ⟨⟨m0, eth0⟩, hm0, h⟩ := Library.bind_ok_inv h
      rw [hs2_med] at hm0; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hm0
      obtain ⟨⟨e0, b2⟩, he0, h⟩ := Library.bind_ok_inv h
      rw [hs2_en] at he0; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj he0
      obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hs3
      obtain rfl := Library.ok_inj hs3
      have hs3_eq : ({ s2 with medium := .Ethernet, nd := { s2.nd with enabled := .Yes } } : PLink) = s2 := by
        cases s2 with
        | mk =>
          simp only at hs2_med hs2_en
          cases ‹nd.Nd _ _ _ _ _ _ _ _ _›; simp only at hs2_en; subst hs2_med hs2_en; rfl
      rw [hs3_eq] at h
      obtain ⟨⟨own, s4⟩, hnew, h⟩ := Library.bind_ok_inv h
      have hnew_spec : PlacesReplaceBase s2 s4 ∧ s4.now = s2.now ∧ s4.addresses = s2.addresses ∧ s4.addresses_len = s2.addresses_len ∧
          owedList s4 = owedList s2 ∧ s4.nd.own = s2.nd.own ∧ s4.nd.own_len = s2.nd.own_len ∧
          own.address = addr ∧ own.anycast = anycast ∧
          (anycast = false → own.state = .Tentative ∧ own.dad.sent = 0#u32 ∧ own.nonce.val < 2 ^ 48) ∧
          (anycast = true → own.state = .Assigned) := by
        unfold discovery.Link.new_own at hnew; rw [hs2_med, hs2_dad] at hnew; simp only [Std.bind_ok] at hnew
        obtain ⟨b1, hb1, hnew⟩ := Library.bind_ok_inv hnew
        have hb1_eq : b1 = !anycast := by
          unfold nd.needs_dad nd.DUP_ADDR_DETECT_TRANSMITS at hb1; cases anycast <;> simp at hb1
          · exact hb1.symm
          · exact hb1
        subst hb1_eq; cases anycast with
        | false =>
          simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hnew
          obtain ⟨at_, _, hnew⟩ := Library.bind_ok_inv hnew
          obtain ⟨⟨nonce, n1⟩, hdraw, hnew⟩ := Library.bind_ok_inv hnew
          obtain ⟨s4', hsched, hok⟩ := Library.bind_ok_inv hnew
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
          have hsch := LinkEffect.schedule_keeps_parts Effect.Places.placesMem hsched
          have hdraw_fr : n1 = { s2.nd with nonces := n1.nonces } ∧ nonce.val < 2 ^ 48 := by
            unfold nd.Nd.draw_nonce at hdraw
            obtain ⟨⟨r, _⟩, hdr, hok2⟩ := Library.bind_ok_inv hdraw; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok2
            refine ⟨rfl, ?_⟩
            unfold nd.draw_nonce_from at hdr
            obtain ⟨bc, _, hdr⟩ := Library.bind_ok_inv hdr
            cases bc with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hdr; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hdr; decide
            | true =>
              simp only [↓reduceIte] at hdr
              obtain ⟨⟨i, _⟩, _, hdr⟩ := Library.bind_ok_inv hdr
              simp only [Std.lift, Std.bind_ok, Std.uncurry_apply_pair] at hdr
              split at hdr
              · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hdr; decide
              · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hdr
                change (i &&& 281474976710655#u64).val < 2 ^ 48
                have hle : (i &&& 281474976710655#u64).val ≤ (281474976710655#u64).val := by
                  rw [UScalar.val_and]; exact Nat.and_le_right
                have hv : (281474976710655#u64).val = 281474976710655 := rfl
                omega
          have how4 : owedList s4' = owedList s2 := by
            unfold owedList; rw [hsch .owed (by decide), hsch .owedStart (by decide), hsch .owedLen (by decide)]
          refine ⟨⟨by rw [hsch .medium (by decide)], hsch .address (by decide), hsch .deviceMtu (by decide),
            by rw [hsch .ndLinkMtu (by decide), hdraw_fr.1], by rw [hsch .ndCache (by decide), hdraw_fr.1],
            by rw [hsch .ndNsUnheld (by decide), hdraw_fr.1], by rw [hsch .ndRetransMs (by decide), hdraw_fr.1],
            hsch .unreachableMs (by decide), hsch .neighbours (by decide), hsch .neighboursUsed (by decide), hsch .neighbourHint (by decide),
            hsch .ipv4Broadcasts (by decide), hsch .broadcastsLen (by decide), hsch .receiveLimit (by decide), by rw [hsch .now (by decide)]⟩,
            hsch .now (by decide), hsch .addresses (by decide), hsch .addressesLen (by decide), how4,
            by rw [hsch .ndOwn (by decide), hdraw_fr.1], by rw [hsch .ndOwnLen (by decide), hdraw_fr.1], rfl, rfl,
            (fun _ => ⟨rfl, by simp [LinkEffect.no_own_eq], hdraw_fr.2⟩), (fun h => by cases h)⟩
        | true =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hnew
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnew
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), (fun _ => rfl)⟩
      obtain ⟨⟨os, assigned_now⟩, hos, h⟩ := Library.bind_ok_inv h
      have hos_eq : os = own.state := by cases hst : own.state <;> rw [hst] at hos <;> exact (Library.ok_pair_inj hos).1.symm
      subst hos_eq
      change (do let (s, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s4.nd.own
                 let (_, iback) ← Slice.index_mut_usize s s4.nd.own_len
                 let i1 ← s4.nd.own_len + 1#usize
                 let i2 ← lift (core.num.U64.wrapping_add s4.nd.generation 1#u64)
                 if assigned_now = true then
                   let i3 ← if true = true then ok 0#u64 else ok s4.due
                   let (_, s5) ← Link.owe_up Effect.Places.placesMem
                     { s4 with nd := { s4.nd with own := back (iback own), own_len := i1, generation := i2 }, due := i3 }
                     (OwedUp.Address (.Assigned addr))
                   ok s5
                 else ok { s4 with nd := { s4.nd with own := back (iback own), own_len := i1, generation := i2 } }) = ok l' at h
      rw [LinkLayerState.array_as_mut_eq, Std.bind_ok] at h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, iback⟩, him, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h; rw [Std.lift, Std.bind_ok] at h
      have hs2_le : s2.nd.own_len.val ≤ 8 := by
        unfold discovery.Link.withdraw_own at hwd
        obtain ⟨at_, _, hwd⟩ := Library.bind_ok_inv hwd
        split at hwd
        · obtain rfl := Library.ok_inj hwd; rw [hs1_base.2.2]; exact hinv.own_len_le
        · obtain ⟨_, _, hwd⟩ := Library.bind_ok_inv hwd; obtain ⟨f, hf, hwd⟩ := Library.bind_ok_inv hwd
          obtain ⟨⟨_, _⟩, _, hwd⟩ := Library.bind_ok_inv hwd; simp only [Std.uncurry_apply_pair] at hwd
          obtain ⟨_, _, hwd⟩ := Library.bind_ok_inv hwd; rw [Std.lift, Std.bind_ok] at hwd
          obtain ⟨_, _, hwd⟩ := Library.bind_ok_inv hwd; obtain rfl := Library.ok_inj hwd
          have := Library.sub_ok_val hf; rw [hs1_base.2.2] at this; dsimp only; have := hinv.own_len_le; omega
      have hroom4 : s4.nd.own_len.val < 8 := by
        rw [hnew_spec.2.2.2.2.2.2.1]
        have : s2.nd.own_len.val ≠ 8 := fun e => hfull (by rw [hcap8]; exact UScalar.eq_of_val_eq e)
        omega
      obtain ⟨p0, hp0, _, hwr⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s4.nd.own.to_slice s4.nd.own_len (by simp [Slice.length, Array.val_to_slice, s4.nd.own.property]; exact hroom4))
      have hiback_eq : iback = p0.2 := congrArg Prod.snd (Library.ok_inj (him.symm.trans hp0))
      have hval_put : (LinkLayerState.arrayMutBack s4.nd.own (iback own)).val = s4.nd.own.val.set s4.nd.own_len.val own := by
        have h1 : (p0.2 own).val = s4.nd.own.val.set s4.nd.own_len.val own := by
          rw [show p0.2 own = s4.nd.own.to_slice.set s4.nd.own_len own from congrFun hwr own, LinkLayerArp.slice_set_val, Array.val_to_slice]
        rw [hiback_eq, LinkLayerState.arrayMutBack_val s4.nd.own (p0.2 own) (by rw [h1, List.length_set, s4.nd.own.property]), h1]
      have hi1_eq : i1.val = s4.nd.own_len.val + 1 := by rw [Library.add_val hi1]; rfl
      have hrows_put : (LinkLayerState.arrayMutBack s4.nd.own (iback own)).val.take i1.val =
          (l.nd.own.val.take l.nd.own_len.val).filter (fun o => o.address != addr) ++ [own] := by
        rw [hval_put, hi1_eq, List.take_succ_eq_append_getElem (by rw [List.length_set, s4.nd.own.property]; exact hroom4),
          List.take_set_of_le (le_refl _), List.getElem_set_self, hnew_spec.2.2.2.2.2.1, hnew_spec.2.2.2.2.2.2.1, hs2_rows]
      have hfinal : PlacesReplaceBase s4 l' ∧ l'.now = s4.now ∧ l'.addresses = s4.addresses ∧ l'.addresses_len = s4.addresses_len ∧
          owedList l' = owedList s4 ∧ l'.nd.own = LinkLayerState.arrayMutBack s4.nd.own (iback own) ∧ l'.nd.own_len = i1 := by
        cases assigned_now with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h
          exact ⟨⟨hnew_spec.1.medium, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩,
            rfl, rfl, rfl, rfl, rfl, rfl⟩
        | true =>
          simp only [↓reduceIte, Std.bind_ok] at h
          obtain ⟨⟨_, s5⟩, howe, hok⟩ := Library.bind_ok_inv h; obtain rfl := Library.ok_inj hok
          have hkq := LinkEffect.queue_up_keeps_parts Effect.Places.placesMem ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe)
          have how5 : owedList s5 = owedList s4 := by
            unfold owedList; rw [hkq .owed (by decide), hkq .owedStart (by decide), hkq .owedLen (by decide)]
          exact ⟨⟨by rw [hkq .medium (by decide)]; exact hnew_spec.1.medium, hkq .address (by decide),
            hkq .deviceMtu (by decide), hkq .ndLinkMtu (by decide), hkq .ndCache (by decide),
            hkq .ndNsUnheld (by decide), hkq .ndRetransMs (by decide),
            hkq .unreachableMs (by decide), hkq .neighbours (by decide), hkq .neighboursUsed (by decide), hkq .neighbourHint (by decide),
            hkq .ipv4Broadcasts (by decide), hkq .broadcastsLen (by decide), hkq .receiveLimit (by decide), by rw [hkq .now (by decide)]⟩,
            hkq .now (by decide), hkq .addresses (by decide), hkq .addressesLen (by decide), how5,
            hkq .ndOwn (by decide), hkq .ndOwnLen (by decide)⟩
      refine ⟨(hs2_base.1.trans hnew_spec.1).trans hfinal.1,
        hfinal.2.1.trans (hnew_spec.2.1.trans hs2_now),
        hfinal.2.2.1.trans (hnew_spec.2.2.1.trans hs2_base.2.1),
        hfinal.2.2.2.1.trans (hnew_spec.2.2.2.1.trans hs2_base.2.2.1),
        (hfinal.2.2.2.2.1.trans hnew_spec.2.2.2.2.1) ▸ hs2_base.2.2.2,
        Or.inr (Or.inr ⟨own, hnew_spec.2.2.2.2.2.2.2.1, hnew_spec.2.2.2.2.2.2.2.2.1,
          hnew_spec.2.2.2.2.2.2.2.1 ▸ haddr_valid.1, hnew_spec.2.2.2.2.2.2.2.1 ▸ haddr_valid.2.1,
          hnew_spec.2.2.2.2.2.2.2.1 ▸ haddr_valid.2.2,
          hnew_spec.2.2.2.2.2.2.2.2.2.1, hnew_spec.2.2.2.2.2.2.2.2.2.2, by rw [hfinal.2.2.2.2.2.1, hfinal.2.2.2.2.2.2]; exact hrows_put⟩)⟩

end RouterProofs.Contained.Link
