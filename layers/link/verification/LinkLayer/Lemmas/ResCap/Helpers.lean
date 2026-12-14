import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Discovery.GiveUpPlace
import Library

/-! # Pure `ResolutionCapacity` Preservation Across Native `Link` Operations

Proves that every native `Link` transition that is not already covered by
`LinkLayerWakeProgress` (`pull_preserves_resolution_capacity`,
`call_preserves_resolution_capacity`, `prepare_preserves_resolution_capacity`)
preserves `LinkLayerState.ResolutionCapacity`:

1. `resolve4_preserves_resolution_capacity` (`Link.resolve4`, IPv4 `want`)
2. `resolve6_preserves_resolution_capacity` (`discovery.Link.resolve6`, IPv6 `want`)
3. `wrap_preserves_resolution_capacity` (`Link.wrap`, IPv4 & IPv6 `wrap`)
4. `emit_preserves_resolution_capacity` (`Link.emit`, all frame emission paths)
5. `unsent_preserves_resolution_capacity` (`Link.unsent`, refusal paths)
6. `arrive_preserves_resolution_capacity` (`Link.arrive`, Ethernet ARP & IPv6 ND)

This file: `CacheNodup`, `ResCapInv`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerResCap

/-- No duplicate nonzero addresses in the 8-slot IPv6 Neighbor Cache (`inv.cache_nodup`). -/
def CacheNodup (s : ArrayLink) : Prop :=
  ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ a b,
    s.nd.cache.val[i]? = some a → s.nd.cache.val[j]? = some b →
    a.address ≠ 0#u128 → b.address ≠ 0#u128 → a.address ≠ b.address

/-- Combined pure invariant preserved by all native `Link` transitions. -/
def ResCapInv (s : ArrayLink) : Prop :=
  ResolutionCapacity s ∧ CacheNodup s ∧ s.upward_notices.val ≤ 16

theorem resCapInv_owed_up_len_le {s : ArrayLink} (h : ResCapInv s) :
    s.owed_up_len.val ≤ 32 := by
  have hc := h.1
  unfold ResolutionCapacity at hc
  omega

theorem resCapInv_frame {s after : ArrayLink} (h : ResCapInv s)
    (arp : after.neighbours = s.neighbours)
    (cache : after.nd.cache = s.nd.cache)
    (len : after.owed_up_len.val ≤ s.owed_up_len.val)
    (upward : after.upward_notices = s.upward_notices := by rfl) :
    ResCapInv after :=
  ⟨h.1.frame arp cache len, by unfold CacheNodup; rw [cache]; exact h.2.1,
    by rw [upward]; exact h.2.2⟩

theorem result_bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y :=
  Library.bind_ok_inv h

theorem cache_len_8 (s : ArrayLink) : s.nd.cache.val.length = 8 :=
  s.nd.cache.property

private theorem nb_len_8 (s : ArrayLink) : s.neighbours.val.length = 8 :=
  s.neighbours.property

private theorem slice_set_val {α : Type} (sl : Slice α) (i : Usize) (v : α) :
    (sl.set i v).val = sl.val.set i.val v := by
  simp [Slice.set, Slice.setAtNat]

theorem cache_len_ok (n : ArrayNd) : nd.Nd.cache_len Mem n = ok 8#usize := by
  unfold nd.Nd.cache_len
  simp only [array_as_ref_eq, Std.bind_ok]
  congr 1
  exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, n.cache.property])

private theorem nb_len_ok (s : ArrayLink) : Link.neighbours_len Mem s = ok 8#usize := by
  unfold Link.neighbours_len
  simp only [array_as_ref_eq, Std.bind_ok]
  congr 1
  exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])

theorem routers_len_ok (n : ArrayNd) : nd.Nd.routers_len Mem n = ok 2#usize := by
  unfold nd.Nd.routers_len
  simp only [array_as_ref_eq, Std.bind_ok]
  congr 1
  exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, n.routers.property])

theorem cacheNodup_set_zero {s after : ArrayLink} {idx : Nat}
    (hnd : CacheNodup s) (hcache : after.nd.cache.val = s.nd.cache.val.set idx nd.NO_NEIGHBOUR6) :
    CacheNodup after := by
  intro i j hi hj hne a b ha hb haz hbz
  rw [hcache] at ha hb
  by_cases hi' : i = idx
  · subst hi'
    rw [List.getElem?_set_self (by rw [cache_len_8]; exact hi), Option.some.injEq] at ha
    subst ha; exact absurd (by simp [nd.NO_NEIGHBOUR6]) haz
  · by_cases hj' : j = idx
    · subst hj'
      rw [List.getElem?_set_self (by rw [cache_len_8]; exact hj), Option.some.injEq] at hb
      subst hb; exact absurd (by simp [nd.NO_NEIGHBOUR6]) hbz
    · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      rw [List.getElem?_set_ne (Ne.symm hj')] at hb
      exact hnd i j hi hj hne a b ha hb haz hbz

theorem cacheNodup_set_same_addr {s after : ArrayLink} {idx : Nat} {row rep : nd.Neighbour6}
    (hnd : CacheNodup s) (hread : s.nd.cache.val[idx]? = some row)
    (hcache : after.nd.cache.val = s.nd.cache.val.set idx rep)
    (haddr : rep.address = row.address) :
    CacheNodup after := by
  intro i j hi hj hne a b ha hb haz hbz
  rw [hcache] at ha hb
  by_cases hi' : i = idx
  · subst hi'
    rw [List.getElem?_set_self (by rw [cache_len_8]; exact hi), Option.some.injEq] at ha
    subst ha
    have hj' : j ≠ i := Ne.symm hne
    rw [List.getElem?_set_ne (Ne.symm hj')] at hb
    rw [haddr] at haz ⊢
    exact hnd i j hi hj hne row b hread hb haz hbz
  · by_cases hj' : j = idx
    · subst hj'
      rw [List.getElem?_set_self (by rw [cache_len_8]; exact hj), Option.some.injEq] at hb
      subst hb
      rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      rw [haddr] at hbz ⊢
      exact hnd i j hi hj hne a row ha hread haz hbz
    · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      rw [List.getElem?_set_ne (Ne.symm hj')] at hb
      exact hnd i j hi hj hne a b ha hb haz hbz

theorem cacheNodup_set_fresh {s after : ArrayLink} {idx : Nat} {rep : nd.Neighbour6}
    (hnd : CacheNodup s) (hcache : after.nd.cache.val = s.nd.cache.val.set idx rep)
    (hfresh : ∀ k < 8, k ≠ idx → ∀ nb, s.nd.cache.val[k]? = some nb → nb.address ≠ rep.address) :
    CacheNodup after := by
  intro i j hi hj hne a b ha hb haz hbz
  rw [hcache] at ha hb
  by_cases hi' : i = idx
  · subst hi'
    rw [List.getElem?_set_self (by rw [cache_len_8]; exact hi), Option.some.injEq] at ha
    subst ha
    rw [List.getElem?_set_ne hne] at hb
    exact Ne.symm (hfresh j hj (Ne.symm hne) b hb)
  · by_cases hj' : j = idx
    · subst hj'
      rw [List.getElem?_set_self (by rw [cache_len_8]; exact hj), Option.some.injEq] at hb
      subst hb
      rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      exact hfresh i hi hi' a ha
    · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
      rw [List.getElem?_set_ne (Ne.symm hj')] at hb
      exact hnd i j hi hj hne a b ha hb haz hbz

theorem countP_set_le_add_one {α : Type} (p : α → Bool) (l : List α) (idx : Nat)
    (x : α) (hlt : idx < l.length) :
    (l.set idx x).countP p ≤ l.countP p + 1 := by
  have hread : l[idx]? = some (l[idx]'hlt) := List.getElem?_eq_getElem hlt
  have hparts : l = l.take idx ++ (l[idx]'hlt) :: l.drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx l, List.drop_eq_getElem_cons hlt]
  have htake : (l.take idx).length = idx := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  have hupd : l.set idx x = l.take idx ++ x :: l.drop (idx + 1) := by
    conv_lhs => rw [hparts, List.set_append, htake, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.set_cons_zero]
  rw [hupd]
  conv_rhs => rw [hparts]
  simp only [List.countP_append, List.countP_cons]
  cases p x <;> cases p (l[idx]'hlt) <;> simp <;> omega

theorem slice_update_ok_bounds {α : Type} {n : Usize} (arr : Std.Array α n)
    (idx : Usize) (v : α) (sl : Slice α) (h : arr.to_slice.update idx v = ok sl) :
    idx.val < arr.val.length ∧ (arrayMutBack arr sl).val = arr.val.set idx.val v := by
  have hlt : idx.val < arr.val.length := by
    by_contra hge
    have hnone : arr.val[idx.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    unfold Slice.update at h
    simp [Array.val_to_slice, hnone] at h
  have hlt_n : idx.val < n.val := by rw [← arr.property]; exact hlt
  obtain ⟨sl', hsl', hsl'v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec arr.to_slice idx v (by simp [Slice.length, Array.val_to_slice, arr.property]; exact hlt_n))
  rw [hsl', ok.injEq] at h; subst h
  have hb : sl'.val = arr.val.set idx.val v := by rw [hsl'v, slice_set_val, Array.val_to_slice]
  exact ⟨hlt, (arrayMutBack_val arr sl' (by rw [hb, List.length_set]; exact arr.property)).trans hb⟩

theorem slice_index_mut_ok_bounds {α : Type} {n : Usize} (arr : Std.Array α n)
    (idx : Usize) (e : α) (back : α → Slice α)
    (h : arr.to_slice.index_mut_usize idx = ok (e, back)) :
    idx.val < arr.val.length ∧ arr.val[idx.val]? = some e ∧
    ∀ v, (arrayMutBack arr (back v)).val = arr.val.set idx.val v := by
  have hlt : idx.val < arr.val.length := by
    by_contra hge
    have hnone : arr.val[idx.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    unfold Slice.index_mut_usize Slice.index_usize at h
    simp [Array.val_to_slice, hnone] at h
  have hlt_n : idx.val < n.val := by rw [← arr.property]; exact hlt
  obtain ⟨⟨e', back'⟩, him, he', hbv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec arr.to_slice idx (by simp [Slice.length, Array.val_to_slice, arr.property]; exact hlt_n))
  rw [him, ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  refine ⟨hlt, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hlt, Option.some.injEq]
    simpa [Array.val_to_slice] using he'.symm
  · intro v
    have hb : (back' v).val = arr.val.set idx.val v := by rw [congrFun hbv v, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val arr (back' v) (by rw [hb, List.length_set]; exact arr.property)).trans hb

theorem slice_index_ok_bounds {α : Type} {n : Usize} (arr : Std.Array α n)
    (idx : Usize) (e : α) (h : arr.to_slice.index_usize idx = ok e) :
    idx.val < arr.val.length ∧ arr.val[idx.val]? = some e := by
  have hlt : idx.val < arr.val.length := by
    by_contra hge
    have hnone : arr.val[idx.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    unfold Slice.index_usize at h
    simp [Array.val_to_slice, hnone] at h
  have hlt_n : idx.val < n.val := by rw [← arr.property]; exact hlt
  obtain ⟨e', hi, he'⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec arr.to_slice idx (by simp [Slice.length, Array.val_to_slice, arr.property]; exact hlt_n))
  rw [hi, ok.injEq] at h; subst h
  refine ⟨hlt, ?_⟩
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq]
  simpa [Array.val_to_slice] using he'.symm

/-! ## Section 1: Small Frame-Preserving Helpers -/

theorem owe_up_preserves_resCapInv {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_len = s.owed_len ∧
    (s'.owed_up_len = s.owed_up_len ∨ s'.owed_up_len.val ≤ 16) := by
  unfold Link.owe_up Link.queue_up at h
  by_cases hlt : s.owed_up_len < s.upward_notices
  · rw [ite_eq_left hlt] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨len1, hlen1, h⟩ := result_bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    have h16 := hr.2.2
    have hltv : s.owed_up_len.val < 16 := by
      have : s.owed_up_len.val < s.upward_notices.val := hlt
      omega
    obtain ⟨r, hr_ok, hrv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
    rw [hr_ok, ok.injEq] at hlen1; subst hlen1
    have h1v : (1#usize).val = 1 := rfl
    refine ⟨⟨resolution_capacity_of_ordinary_length _ (by change r.val ≤ 16; omega), hr.2⟩, rfl, rfl, rfl, Or.inr (by change r.val ≤ 16; omega)⟩
  · rw [ite_eq_right hlt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact ⟨hr, rfl, rfl, rfl, Or.inl rfl⟩

theorem pop_owed_fields {s s' : ArrayLink} {item : Owed} {k : Usize}
    (h : Link.pop_owed Mem s k = ok (item, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.owed_len.val + 1 = s.owed_len.val ∧ s'.upward_notices = s.upward_notices := by
  unfold Link.pop_owed at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨l1, hl1, h⟩ := result_bind_eq_ok h
  have hge1 : 1 ≤ s.owed_len.val := by
    by_contra hlt
    have h0 : s.owed_len = 0#usize := UScalar.eq_of_val_eq (by change s.owed_len.val = 0; omega)
    rw [h0] at hl1; simp [HSub.hSub, UScalar.sub] at hl1
  obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  rw [hr, ok.injEq] at hl1; subst hl1
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  have h1v : (1#usize).val = 1 := rfl
  exact ⟨rfl, rfl, rfl, by dsimp only; omega, rfl⟩

theorem owe_fields {s s' : ArrayLink} {item : Owed} {b : Bool}
    (h : Link.owe Mem s item = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.upward_notices = s.upward_notices := by
  unfold Link.owe at h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split_ifs at h
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem owe_nd_fields {s s' : ArrayLink} {out : ndwire.NdOut} {b : Bool}
    (h : discovery.Link.owe_nd Mem s out = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.upward_notices = s.upward_notices := by
  unfold discovery.Link.owe_nd at h
  obtain ⟨bw, -, h⟩ := result_bind_eq_ok h
  cases bw with
  | true => simp only [↓reduceIte] at h; exact owe_fields h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem schedule_fields {s s' : ArrayLink} {t : U64}
    (h : Link.schedule Mem s t = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.owed_len = s.owed_len ∧ s'.upward_notices = s.upward_notices := by
  rw [schedule_spec, ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem note_ns_evicted_fields {s s' : ArrayLink} {w : When}
    (h : discovery.Link.note_ns_evicted Mem s w = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_up_len = s.owed_up_len ∧ s'.owed_len = s.owed_len := by
  rw [note_ns_evicted_spec, ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem ask_at_fields {s s' : ArrayLink} {t : U64}
    (h : Link.ask_at Mem s t = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  unfold Link.ask_at at h
  split_ifs at h
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    split_ifs at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)
  · rw [Std.bind_ok] at h
    split_ifs at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)

theorem drop_router_cache {n n' : ArrayNd} {addr : U128}
    (h : nd.Nd.drop_router Mem n addr = ok n') : n'.cache = n.cache := by
  unfold nd.Nd.drop_router at h
  split_ifs at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    rw [ok.injEq] at h; rw [← h]

theorem set_dest_cache {n n' : ArrayNd} {dst hop : U128}
    (h : nd.Nd.set_dest Mem n dst hop = ok n') : n'.cache = n.cache := by
  unfold nd.Nd.set_dest at h
  simp only [array_as_ref_eq, Std.bind_ok] at h
  split_ifs at h
  · rw [ok.injEq] at h; rw [← h]
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    rw [ok.injEq] at h; rw [← h]

private theorem owe_parameters_resCapInv_frame {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_len = s.owed_len ∧
    (s'.owed_up_len = s.owed_up_len ∨ s'.owed_up_len.val ≤ 16) := by
  unfold discovery.Link.owe_parameters at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, howe, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨cap, neighbours, ndEq, owedLen, capacity⟩ := owe_up_preserves_resCapInv howe hr
  split at h <;> (rw [ok.injEq] at h; rw [← h])
  · exact ⟨resCapInv_frame cap rfl rfl (le_refl _), neighbours, congrArg (·.cache) ndEq, owedLen, capacity⟩
  · exact ⟨cap, neighbours, congrArg (·.cache) ndEq, owedLen, capacity⟩

theorem owe_parameters_preserves_resCapInv {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') (hr : ResCapInv s) : ResCapInv s' :=
  (owe_parameters_resCapInv_frame h hr).1

private theorem routers_changed_resCapInv_frame {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_len = s.owed_len ∧
    (s'.owed_up_len = s.owed_up_len ∨ s'.owed_up_len.val ≤ 16) := by
  unfold discovery.Link.routers_changed at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split at h
  · have frame := owe_parameters_resCapInv_frame h (resCapInv_frame hr rfl rfl (le_refl _))
    exact frame
  · rw [ok.injEq] at h; rw [← h]
    exact ⟨resCapInv_frame hr rfl rfl (le_refl _), rfl, rfl, rfl, Or.inl rfl⟩

theorem remove_router_preserves_resCapInv {s s' : ArrayLink} {addr : U128}
    (h : discovery.Link.remove_router Mem s addr = ok s') (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_len = s.owed_len ∧
    (s'.owed_up_len = s.owed_up_len ∨ s'.owed_up_len.val ≤ 16) := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]
    exact ⟨hr, rfl, rfl, rfl, Or.inl rfl⟩
  · obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, hdrop, h⟩ := result_bind_eq_ok h
    have cache := drop_router_cache hdrop
    obtain ⟨cap, neighbours, kept, owedLen, length⟩ :=
      routers_changed_resCapInv_frame h (resCapInv_frame hr rfl cache (le_refl _))
    exact ⟨cap, neighbours, kept.trans cache, owedLen, length⟩

theorem routers_changed_preserves_resCapInv {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') (hr : ResCapInv s) : ResCapInv s' :=
  (routers_changed_resCapInv_frame h hr).1

theorem pass_router_preserves_resCapInv {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.pass_router Mem s router = ok s') (hr : ResCapInv s) : ResCapInv s' := by
  unfold discovery.Link.pass_router at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split at h
  · rw [ok.injEq] at h
    subst h
    exact hr
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    exact routers_changed_preserves_resCapInv h (resCapInv_frame hr rfl rfl (le_refl _))

theorem router_lifetime_preserves_resCapInv {s s' : ArrayLink} {now : U64} {r : U128} {lt : U16}
    (h : discovery.Link.router_lifetime Mem s now r lt = ok s') (hr : ResCapInv s) :
    ResCapInv s' := by
  unfold discovery.Link.router_lifetime at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    split at h
    · obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := result_bind_eq_ok h
      have cache := drop_router_cache hn1
      exact routers_changed_preserves_resCapInv h (resCapInv_frame hr rfl cache (le_refl _))
    · rw [ok.injEq] at h; rw [← h]; exact hr
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact hr
      · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨n2, hn2, h⟩ := result_bind_eq_ok h
        have hn2_c : n2.cache = s.nd.cache := by
          split at hn2
          · exact drop_router_cache hn2
          · rw [ok.injEq] at hn2; rw [← hn2]
        obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
        obtain ⟨next, hrouter, h⟩ := result_bind_eq_ok h
        have hcap : ResCapInv next :=
          routers_changed_preserves_resCapInv hrouter (resCapInv_frame hr rfl hn2_c (le_refl _))
        have hs := schedule_fields h
        exact resCapInv_frame hcap hs.1 (congrArg (·.cache) hs.2.1)
          (by rw [hs.2.2.1]) hs.2.2.2.2
    · obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨next, hrouter, h⟩ := result_bind_eq_ok h
      have hcap : ResCapInv next := by
        rw [ok.injEq] at hrouter; rw [← hrouter]
        exact resCapInv_frame hr rfl rfl (le_refl _)
      have hs := schedule_fields h
      exact resCapInv_frame hcap hs.1 (congrArg (·.cache) hs.2.1)
        (by rw [hs.2.2.1]) hs.2.2.2.2

private theorem drop_owed_na_to_fields {s s' : ArrayLink} {dst : U128}
    (h : discovery.Link.drop_owed_na_to Mem s dst = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.upward_notices = s.upward_notices := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.drop_owed_na_to_loop Mem x dst sz k = ok
        (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.resolution_serial, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      y.neighbours = x.neighbours ∧ y.nd = x.nd ∧ y.owed_up_len = x.owed_up_len ∧
      y.upward_notices = x.upward_notices := by
    intro m; induction m with
    | zero =>
      intro x y sz k hle hm hl
      rw [discovery.Link.drop_owed_na_to_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      rcases hl with ⟨_, _, _, _, _, _, _, _, _, hnb, _, _, _, _, _, hnd, _, _, _, _, _, houl, hun, _, _, _, _⟩
      exact ⟨hnb.symm, hnd.symm, houl.symm, hun.symm⟩
    | succ m ih =>
      intro x y sz k hle hm hl
      have hlt : k < x.owed_len := by scalar_tac
      rw [discovery.Link.drop_owed_na_to_loop.eq_1, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨b, -, hl⟩ := result_bind_eq_ok hl
      cases b with
      | true =>
        simp only [↓reduceIte] at hl
        obtain ⟨⟨_, x1⟩, hpop, hl⟩ := result_bind_eq_ok hl
        have hp := pop_owed_fields hpop
        have hr := ih x1 y sz k (by omega) (by omega) hl
        exact ⟨hr.1.trans hp.1, hr.2.1.trans hp.2.1, hr.2.2.1.trans hp.2.2.1, hr.2.2.2.trans hp.2.2.2.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hr, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        exact ih x y sz r (by omega) (by omega) hl
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
  rcases r with ⟨m, rl, dmtu, a, t, i, ab, bcc, bcl, t1, nu_, nh_, i1, u, serial, n, t2, i2, i3, a1, i4, i5, unot, i6, i7, i8, dfr, ldf, pdf⟩
  simp only [uncurry_apply_pair, ok.injEq] at h; subst h
  exact hloop s.owed_len.val s _ sl.len 0#usize (Nat.zero_le _) (by simp) hr

private theorem resolve_owed_na_fields {s s' : ArrayLink} {now : U64} {dst : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dst en = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.owed_len.val ≤ s.owed_len.val ∧ s'.upward_notices = s.upward_notices := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (link : Std.Array U8 6#usize) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.resolve_owed_na_loop Mem x now dst link sz k = ok
        (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.resolution_serial, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      y.neighbours = x.neighbours ∧ y.nd = x.nd ∧ y.owed_up_len = x.owed_up_len ∧
      y.owed_len.val ≤ x.owed_len.val ∧ y.upward_notices = x.upward_notices := by
    intro m; induction m with
    | zero =>
      intro x y link sz k hle hm hl
      rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      rcases hl with ⟨_, _, _, _, _, _, _, _, _, hnb, _, _, _, _, _, hnd, _, _, hol, _, _, houl, hun, _, _, _, _⟩
      exact ⟨hnb.symm, hnd.symm, houl.symm, by rw [hol], hun.symm⟩
    | succ m ih =>
      intro x y link sz k hle hm hl
      have hlt : k < x.owed_len := by scalar_tac
      rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
      cases item with
      | Arp _ =>
        dsimp only at hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hr, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        exact ih x y link sz r (by omega) (by omega) hl
      | Nd out =>
        dsimp only at hl
        by_cases hdst : out.destination = dst
        · rw [ite_eq_left hdst] at hl
          obtain ⟨⟨_, expired⟩, -, hl⟩ := result_bind_eq_ok hl
          simp only [uncurry_apply_pair] at hl
          cases expired with
          | true =>
            simp only [↓reduceIte] at hl
            obtain ⟨⟨_, x1⟩, hpop, hl⟩ := result_bind_eq_ok hl
            have hp := pop_owed_fields hpop
            have hr := ih x1 y link sz k (by omega) (by omega) hl
            exact ⟨hr.1.trans hp.1, hr.2.1.trans hp.2.1, hr.2.2.1.trans hp.2.2.1, by omega,
              hr.2.2.2.2.trans hp.2.2.2.2⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hl
            obtain ⟨⟨_, back⟩, -, hl⟩ := result_bind_eq_ok hl
            obtain ⟨s2, -, hl⟩ := result_bind_eq_ok hl
            obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
            obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
            rw [hr, ok.injEq] at hk1; subst hk1
            have h1v : (1#usize).val = 1 := rfl
            exact ih { x with owed := back s2 } y link sz r (by dsimp; omega) (by dsimp; omega) hl
        · rw [ite_eq_right hdst] at hl
          obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
          rw [hr, ok.injEq] at hk1; subst hk1
          have h1v : (1#usize).val = 1 := rfl
          exact ih x y link sz r (by omega) (by omega) hl
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨b, -, h⟩ := result_bind_eq_ok h
  split_ifs at h
  · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, le_refl _, rfl⟩
  · obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
    rcases r with ⟨m, rl, dmtu, a, t, i, ab, bcc, bcl, t1, nu_, nh_, i1, u, serial, n, t2, i2, i3, a1, i4, i5, unot, i6, i7, i8, dfr, ldf, pdf⟩
    simp only [uncurry_apply_pair, ok.injEq] at h; subst h
    exact hloop s.owed_len.val s _ en.link sl.len 0#usize (Nat.zero_le _) (by simp) hr

theorem expire_anycast_owed_fields {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem s now = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.upward_notices = s.upward_notices := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.expire_anycast_owed_loop Mem x now sz k = ok
        (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
         y.unreachable_ms, y.resolution_serial, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.upward_notices,
         y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      y.neighbours = x.neighbours ∧ y.nd = x.nd ∧ y.owed_up_len = x.owed_up_len ∧
      y.upward_notices = x.upward_notices := by
    intro m; induction m with
    | zero =>
      intro x y sz k hle hm hl
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      rcases hl with ⟨_, _, _, _, _, _, _, _, _, hnb, _, _, _, _, _, hnd, _, _, _, _, _, houl, hun, _, _, _, _⟩
      exact ⟨hnb.symm, hnd.symm, houl.symm, hun.symm⟩
    | succ m ih =>
      intro x y sz k hle hm hl
      have hlt : k < x.owed_len := by scalar_tac
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨be, -, hl⟩ := result_bind_eq_ok hl
      cases be with
      | true =>
        simp only [↓reduceIte] at hl
        obtain ⟨⟨_, x1⟩, hpop, hl⟩ := result_bind_eq_ok hl
        have hp := pop_owed_fields hpop
        have hr := ih x1 y sz k (by omega) (by omega) hl
        exact ⟨hr.1.trans hp.1, hr.2.1.trans hp.2.1, hr.2.2.1.trans hp.2.2.1,
          hr.2.2.2.trans hp.2.2.2.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hr, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        exact ih x y sz r (by omega) (by omega) hl
  unfold discovery.Link.expire_anycast_owed at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
  rcases r with ⟨m, rl, dmtu, a, t, i, ab, bcc, bcl, t1, nu_, nh_, i1, u, serial, n, t2, i2, i3, a1, i4, i5, unot, i6, i7, i8, dfr, ldf, pdf⟩
  simp only [uncurry_apply_pair, ok.injEq] at h; subst h
  exact hloop s.owed_len.val s _ sl.len 0#usize (Nat.zero_le _) (by simp) hr

theorem give_up_place_fields {s s' : ArrayLink} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place Mem s ev = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_len = s.owed_len ∧
    s'.upward_notices = s.upward_notices ∧
    (b = false → s' = s) ∧
    (b = true → s'.owed_up_len.val =
      s.owed_up_len.val + match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0) := by
  cases (LinkEffect.give_up_place_effect Mem s ev b s').mp h with
  | idle notResolving =>
    refine ⟨rfl, rfl, rfl, rfl, (fun hc => by cases hc), fun _ => ?_⟩
    have noNotice : (match ev.entry.reach, ev.failed with | .Incomplete, false => 1 | _, _ => 0) = 0 := by
      cases hrc : ev.entry.reach <;> cases hfl : ev.failed <;>
        first | exact (notResolving ⟨hrc, hfl⟩).elim | rfl
    simp [noNotice]
  | resolving hrc hfl capacity h =>
    rw [up_capacity_spec, ok.injEq] at capacity
    subst capacity
    unfold Link.queue_up at h
    by_cases hlt32 : s.owed_up_len < 32#usize
    · rw [ite_eq_left hlt32] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨len1, hlen1, h⟩ := result_bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hltv : s.owed_up_len.val < 32 := hlt32
      obtain ⟨r, hr_ok, hrv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
      rw [hr_ok, ok.injEq] at hlen1; subst hlen1
      have h1v : (1#usize).val = 1 := rfl
      refine ⟨rfl, rfl, rfl, rfl, (fun hc => by cases hc), (fun _ => by
        have : r.val = s.owed_up_len.val + 1 := by omega
        simpa [hrc, hfl] using this)⟩
    · rw [ite_eq_right hlt32, ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, (fun _ => rfl), (fun hc => by cases hc)⟩

theorem refresh_deadlines_resCapInv {s s' : ArrayLink}
    (h : discovery.Link.refresh_deadlines Mem s = ok s') (hr : ResCapInv s) :
    ResCapInv s' := by
  have hloop1 : ∀ (m : Nat) (arr arr' : Std.Array nd.Neighbour6 8#usize) (ret rch : U64) (k : Usize),
      k.val ≤ 8 → 8 - k.val = m →
      discovery.Link.refresh_deadlines_loop1 Mem arr ret rch 8#usize k = ok arr' →
      arr'.val.map (fun r => (r.address, r.failed, r.entry.reach)) =
        arr.val.map (fun r => (r.address, r.failed, r.entry.reach)) := by
    intro m; induction m with
    | zero =>
      intro arr arr' ret rch k hk hm hl
      rw [discovery.Link.refresh_deadlines_loop1.eq_1, ite_eq_right (show ¬ (k < 8#usize) by scalar_tac), ok.injEq] at hl
      rw [hl]
    | succ m ih =>
      intro arr arr' ret rch k hk hm hl
      have hlt : k < 8#usize := by scalar_tac
      rw [discovery.Link.refresh_deadlines_loop1.eq_1, ite_eq_left hlt] at hl
      simp only [array_as_ref_eq, Std.bind_ok] at hl
      obtain ⟨n, -, hl⟩ := result_bind_eq_ok hl
      split_ifs at hl
      · obtain ⟨dl, -, hl⟩ := result_bind_eq_ok hl
        simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hl
        obtain ⟨⟨n1, back⟩, him, hl⟩ := result_bind_eq_ok hl
        obtain ⟨klt, hread, hback⟩ := slice_index_mut_ok_bounds arr k n1 back him
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hrok, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        have hrec := ih (arrayMutBack arr (back { n1 with deadline := dl })) arr' ret rch r (by omega) (by omega) hl
        rw [hrec, hback]
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_map]
        by_cases hik : i = k.val
        · subst hik
          rw [List.getElem_set_self]
          have hkl : k.val < arr.val.length := by rw [arr.property]; simp at hi2; exact hi2
          have heq : arr.val[k.val]'hkl = n1 := by
            have := List.getElem?_eq_getElem hkl
            rw [hread, Option.some.injEq] at this; exact this.symm
          rw [heq]
        · rw [List.getElem_set_ne (Ne.symm hik)]
      · obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hrok, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        exact ih arr arr' ret rch r (by omega) (by omega) hl
  unfold discovery.Link.refresh_deadlines at h
  obtain ⟨t, -, h⟩ := result_bind_eq_ok h
  rw [cache_len_ok, Std.bind_ok] at h
  obtain ⟨t1, ht1, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  have hmap := hloop1 8 s.nd.cache t1 s.nd.retrans_ms s.nd.reachable_ms 0#usize (by decide) rfl ht1
  have hkey : ∀ i (hi1 : i < t1.val.length) (hi2 : i < s.nd.cache.val.length),
      (t1.val[i]'hi1).address = (s.nd.cache.val[i]'hi2).address ∧
      (t1.val[i]'hi1).failed = (s.nd.cache.val[i]'hi2).failed ∧
      (t1.val[i]'hi1).entry.reach = (s.nd.cache.val[i]'hi2).entry.reach := by
    intro i hi1 hi2
    have h := congrArg (fun l => l[i]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact h
  have hnd_eq : pendingNdCount { s with nd := { s.nd with own := t, cache := t1 } } = pendingNdCount s := by
    unfold pendingNdCount
    change t1.val.countP isPendingNd = s.nd.cache.val.countP isPendingNd
    have hlen : t1.val.length = s.nd.cache.val.length := by rw [t1.property, s.nd.cache.property]
    have hmap_p : t1.val.map isPendingNd = s.nd.cache.val.map isPendingNd := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp only [List.getElem_map]
      obtain ⟨ha, hf, hrch⟩ := hkey i (by rw [t1.property]; simp at hi1; exact hi1) (by rw [s.nd.cache.property]; simp at hi2; exact hi2)
      unfold isPendingNd; rw [ha, hf, hrch]
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hcnt : ∀ (l : List nd.Neighbour6), (l.filter isPendingNd).length = (l.map isPendingNd).count true := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => cases ha : isPendingNd a <;> simp [ha, ih]
    rw [hcnt, hcnt, hmap_p]
  refine ⟨?_, ?_, hr.2.2⟩
  · have hc := hr.1; unfold ResolutionCapacity at hc ⊢
    change s.owed_up_len.val + pendingArpCount s + pendingNdCount { s with nd := { s.nd with own := t, cache := t1 } } ≤ 32
    rw [hnd_eq]; exact hc
  · intro i j hi hj hne a b ha hb haz hbz
    change t1.val[i]? = some a at ha; change t1.val[j]? = some b at hb
    have hi1 : i < t1.val.length := by rw [t1.property]; exact hi
    have hj1 : j < t1.val.length := by rw [t1.property]; exact hj
    have hi2 : i < s.nd.cache.val.length := by rw [s.nd.cache.property]; exact hi
    have hj2 : j < s.nd.cache.val.length := by rw [s.nd.cache.property]; exact hj
    rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at ha
    rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hb
    subst ha; subst hb
    obtain ⟨hai, -, -⟩ := hkey i hi1 hi2
    obtain ⟨haj, -, -⟩ := hkey j hj1 hj2
    rw [hai] at haz ⊢; rw [haj] at hbz ⊢
    exact hr.2.1 i j hi hj hne _ _ (List.getElem?_eq_getElem hi2) (List.getElem?_eq_getElem hj2) haz hbz

theorem dad_timer_preserves_resCapInv {s s' : ArrayLink} {now : U64} {idx : Usize}
    (h : discovery.Link.dad_timer Mem s now idx = ok s') (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.nd.own_len = s.nd.own_len := by
  unfold discovery.Link.dad_timer at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨b, -, h⟩ := result_bind_eq_ok h
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨hr, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, s1⟩, howe, h⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair, ok.injEq] at h; subst h
    have ho := owe_up_preserves_resCapInv howe (resCapInv_frame hr rfl rfl (le_refl _))
    exact ⟨ho.1, by rw [ho.2.2.1]⟩

theorem found_duplicate_preserves_resCapInv {s s' : ArrayLink} {idx : Usize}
    (h : discovery.Link.found_duplicate Mem s idx = ok s') (hr : ResCapInv s) :
    ResCapInv s' := by
  unfold discovery.Link.found_duplicate at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, s1⟩, howe, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair, ok.injEq] at h; subst h
  exact (owe_up_preserves_resCapInv howe (resCapInv_frame hr rfl rfl (le_refl _))).1

/-! ## Section 2: `finish_apply6`, `fail_resolution6`, and `apply6` -/

structure FinishApply6CacheUpdatePost (s s' : ArrayLink) (at' : Usize) (p : nd.Neighbour6) : Prop where
  neighbours : s'.neighbours = s.neighbours
  owed_up_len : s'.owed_up_len = s.owed_up_len
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  at_lt : at'.val < 8
  cache_set : ∃ p', s'.nd.cache.val = s.nd.cache.val.set at'.val p' ∧
    p'.address = p.address ∧ p'.entry = p.entry ∧ p'.failed = p.failed
  upward_notices : s'.upward_notices = s.upward_notices

theorem finish_apply6_cache_update {s s' : ArrayLink} {now : U64} {at' : Usize} {p : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at' p = ok s') :
    FinishApply6CacheUpdatePost s s' at' p := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨⟨sw, _⟩, hsw, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨n, e, i1, i2, i3, s1⟩, hbr, h⟩ := result_bind_eq_ok h
  have hbr_eq : n = s.nd ∧ e = p.entry := by
    split_ifs at hbr
    · obtain ⟨_, -, hbr⟩ := result_bind_eq_ok hbr
      obtain ⟨⟨r, b1⟩, hrb, hbr⟩ := result_bind_eq_ok hbr
      have hr_eq : r = p.entry.reach := by
        cases hr : p.entry.reach <;> rw [hr] at hrb <;> (simp only [ok.injEq, Prod.mk.injEq] at hrb; exact hrb.1.symm)
      obtain ⟨⟨n1, _⟩, hn1, hbr⟩ := result_bind_eq_ok hbr
      have hn1_eq : n1 = s.nd := by
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hn1
          obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
          obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
          rw [ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hbr
      rcases hbr with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hn1_eq, by cases pe : p.entry; simp only [pe] at hr_eq; rw [hr_eq]⟩
    · simp only [ok.injEq, Prod.mk.injEq] at hbr
      rcases hbr with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  rcases hbr_eq with ⟨rfl, rfl⟩
  simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
  obtain ⟨sl3, hsl3, h⟩ := result_bind_eq_ok h
  obtain ⟨hat8, hc_val⟩ := slice_update_ok_bounds s.nd.cache at' _ sl3 hsl3
  rw [cache_len_8] at hat8
  obtain ⟨s_sch, hsch, h⟩ := result_bind_eq_ok h
  have hsch_f := schedule_fields hsch
  obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
  have hs2_f : s2.neighbours = s_sch.neighbours ∧ s2.nd = s_sch.nd ∧
      s2.owed_up_len = s_sch.owed_up_len ∧ s2.owed_len = s_sch.owed_len ∧
      s2.upward_notices = s_sch.upward_notices := by
    cases b1 with
    | true => simp only [↓reduceIte, ok.injEq] at hs2; subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
      exact schedule_fields hs2
  have hres := resolve_owed_na_fields h
  refine ⟨hres.1.trans (hs2_f.1.trans hsch_f.1), hres.2.2.1.trans (hs2_f.2.2.1.trans hsch_f.2.2.1),
    by have := hres.2.2.2.1; rw [hs2_f.2.2.2.1, hsch_f.2.2.2.1] at this; exact this, hat8,
    ⟨{ p with since := i1, deadline := i2, sent := i3, want_ns := s1 }, ?_, rfl, rfl, rfl⟩,
    hres.2.2.2.2.trans (hs2_f.2.2.2.2.trans hsch_f.2.2.2.2)⟩
  rw [hres.2.1, hs2_f.2.1, hsch_f.2.1]; simpa using hc_val

private theorem place_eq_of_nodup {s : ArrayLink} {j : Nat} {nb : nd.Neighbour6} {addr : U128}
    (hnd : CacheNodup s) (hj : j < 8) (hread : s.nd.cache.val[j]? = some nb)
    (haddr : nb.address = addr) (hnz : addr ≠ 0#u128) :
    nd.Nd.place Mem s.nd addr = ok (UScalar.ofNat j (by scalar_tac)) := by
  obtain ⟨pl, place_post⟩ := place_spec s.nd addr
  have hpl := place_post.run
  have hpl_le := place_post.idx_le
  have hpl_lt := place_post.found
  have hpl_ge := place_post.no_dup
  have hlt : pl.val < 8 := by
    by_contra hge
    have h8 : pl.val = 8 := by omega
    exact hpl_ge hnz j (by omega) nb hread haddr
  obtain ⟨_, nb', hread', haddr'⟩ := hpl_lt hlt
  have hjeq : pl.val = j := by
    by_contra hne
    exact hnd pl.val j hlt hj hne nb' nb hread' hread (haddr' ▸ hnz) (haddr ▸ hnz) (haddr'.trans haddr.symm)
  rw [hpl]; congr 1; apply UScalar.eq_of_val_eq; simpa using hjeq

theorem fail_resolution6_preserves_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    {j : Nat} {nb : nd.Neighbour6}
    (hr : ResCapInv s) (hj : j < 8) (hread : s.nd.cache.val[j]? = some nb)
    (hpend : isPendingNd nb = true) (haddr : nb.address = addr)
    (h : discovery.Link.fail_resolution6 Mem s now addr = ok s') :
    ResCapInv s' := by
  have hnz : addr ≠ 0#u128 := by
    unfold isPendingNd at hpend
    simp only [Bool.and_eq_true, bne_iff_ne] at hpend
    rw [← haddr]; exact hpend.1.1
  have hpl := place_eq_of_nodup hr.2.1 hj hread haddr hnz
  let at_ : Usize := UScalar.ofNat j (by scalar_tac)
  have atValue : at_.val = j := by dsimp [at_]; scalar_tac
  have atBound : at_ < (8#usize) := by change at_.val < 8; omega
  have cacheBound : at_.val < s.nd.cache.to_slice.val.length := by
    rw [Array.val_to_slice, s.nd.cache.property, atValue]
    exact hj
  obtain ⟨entry, read, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.cache.to_slice at_ cacheBound)
  change nd.Nd.place Mem s.nd addr = ok at_ at hpl
  unfold discovery.Link.fail_resolution6 at h
  rw [hpl, Std.bind_ok, cache_len_ok, Std.bind_ok, ite_eq_left atBound] at h
  simp only [array_as_ref_eq, read, Std.bind_ok, uncurry_apply_pair] at h
  rw [up_capacity_spec, Std.bind_ok] at h
  obtain ⟨⟨b, s1⟩, hqu, h⟩ := result_bind_eq_ok h
  unfold Link.queue_up at hqu
  by_cases hlt32 : s.owed_up_len < 32#usize
  · rw [ite_eq_left hlt32] at hqu
    obtain ⟨_, -, hqu⟩ := result_bind_eq_ok hqu
    obtain ⟨_, -, hqu⟩ := result_bind_eq_ok hqu
    obtain ⟨_, -, hqu⟩ := result_bind_eq_ok hqu
    obtain ⟨_, -, hqu⟩ := result_bind_eq_ok hqu
    obtain ⟨_, -, hqu⟩ := result_bind_eq_ok hqu
    obtain ⟨len1, hlen1, hqu⟩ := result_bind_eq_ok hqu
    rw [ok.injEq, Prod.mk.injEq] at hqu
    rcases hqu with ⟨rfl, hs1⟩; subst hs1
    have hlen1_v : len1.val = s.owed_up_len.val + 1 := by
      have hltv : s.owed_up_len.val < 32 := hlt32
      obtain ⟨r, hr_ok, hrv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
      rw [hr_ok, ok.injEq] at hlen1; subst hlen1; have h1v : (1#usize).val = 1 := rfl; omega
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨s2, hdrop, h⟩ := result_bind_eq_ok h
    have hd := drop_owed_na_to_fields hdrop
    rw [hd.2.1, cache_len_ok, Std.bind_ok, ite_eq_left atBound] at h
    obtain ⟨mid, h, hpass⟩ := result_bind_eq_ok h
    refine pass_router_preserves_resCapInv hpass ?_
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨dl, -, h⟩ := result_bind_eq_ok h
    simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
    obtain ⟨⟨en, back⟩, him, h_sched⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair] at h_sched
    obtain ⟨_, hread_en, hback⟩ := slice_index_mut_ok_bounds s.nd.cache (UScalar.ofNat j (by scalar_tac)) en back him
    have hidx_v : (UScalar.ofNat j (by scalar_tac) : Usize).val = j := by scalar_tac
    rw [hidx_v] at hread_en
    have hen_eq : en = nb := by rw [hread, Option.some.injEq] at hread_en; exact hread_en.symm
    subst en
    have hsch := schedule_fields h_sched
    have hc_val : mid.nd.cache.val = s.nd.cache.val.set j { nb with deadline := dl, failed := true } := by
      rw [hsch.2.1]; change (arrayMutBack s.nd.cache (back _)).val = _
      rw [hback, hidx_v]
    have hup_s' : mid.owed_up_len.val = s.owed_up_len.val + 1 := by
      rw [hsch.2.2.1, hd.2.2.1]; exact hlen1_v
    refine ⟨?_, cacheNodup_set_same_addr hr.2.1 hread hc_val rfl,
      by rw [hsch.2.2.2.2, hd.2.2.2]; exact hr.2.2⟩
    apply hr.1.replace_nd hread (hsch.1.trans hd.1) hc_val
    have hf : isPendingNd { nb with deadline := dl, failed := true } = false := by
      simp [isPendingNd]
    rw [hup_s', hpend, hf]; simp
  · rw [ite_eq_right hlt32, ok.injEq, Prod.mk.injEq] at hqu
    rcases hqu with ⟨rfl, hs1⟩; subst hs1
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
    exact hr

end LinkLayerResCap
