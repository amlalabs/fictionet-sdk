import LinkLayer.Inv.State
import LinkLayer.Step.Arp
import LinkLayer.Step.Nd.Wire
import LinkLayer.Step.Nd.Core
import LinkLayer.Lemmas.StationSend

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
6. `arrive_preserves_resolution_capacity` (`Link.arrive`, Ethernet ARP & IPv6 ND) -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdWire LinkLayerNdCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerResCap

/-- No duplicate nonzero addresses in the 8-slot IPv6 Neighbor Cache (`inv.cache_nodup`). -/
def CacheNodup (s : ArrayLink) : Prop :=
  ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ a b,
    s.nd.cache.val[i]? = some a → s.nd.cache.val[j]? = some b →
    a.address ≠ 0#u128 → b.address ≠ 0#u128 → a.address ≠ b.address

/-- Combined pure invariant preserved by all native `Link` transitions. -/
def ResCapInv (s : ArrayLink) : Prop :=
  ResolutionCapacity s ∧ CacheNodup s

private theorem resCapInv_owed_up_len_le {s : ArrayLink} (h : ResCapInv s) :
    s.owed_up_len.val ≤ 32 := by
  have hc := h.1
  unfold ResolutionCapacity at hc
  omega

private theorem resCapInv_frame {s after : ArrayLink} (h : ResCapInv s)
    (arp : after.neighbours = s.neighbours)
    (cache : after.nd.cache = s.nd.cache)
    (len : after.owed_up_len.val ≤ s.owed_up_len.val) :
    ResCapInv after :=
  ⟨h.1.frame arp cache len, by unfold CacheNodup; rw [cache]; exact h.2⟩

private theorem result_bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | vis _ _ => simp [hm] at h
  | div => simp [hm] at h
  | ret x => exact ⟨x, rfl, by simpa [hm] using h⟩

private theorem cache_len_8 (s : ArrayLink) : s.nd.cache.val.length = 8 :=
  s.nd.cache.property

private theorem nb_len_8 (s : ArrayLink) : s.neighbours.val.length = 8 :=
  s.neighbours.property

private theorem slice_set_val {α : Type} (sl : Slice α) (i : Usize) (v : α) :
    (sl.set i v).val = sl.val.set i.val v := by
  simp [Slice.set, Slice.setAtNat]

private theorem cache_len_ok (n : ArrayNd) : nd.Nd.cache_len Mem n = ok 8#usize := by
  unfold nd.Nd.cache_len
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  congr 1
  exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, n.cache.property])

private theorem nb_len_ok (s : ArrayLink) : Link.neighbours_len Mem s = ok 8#usize := by
  unfold Link.neighbours_len
  simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
  congr 1
  exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s.neighbours.property])

private theorem routers_len_ok (n : ArrayNd) : nd.Nd.routers_len Mem n = ok 2#usize := by
  unfold nd.Nd.routers_len
  simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok]
  congr 1
  exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, n.routers.property])

private theorem cacheNodup_set_zero {s after : ArrayLink} {idx : Nat}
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

private theorem cacheNodup_set_same_addr {s after : ArrayLink} {idx : Nat} {row rep : nd.Neighbour6}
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

private theorem cacheNodup_set_fresh {s after : ArrayLink} {idx : Nat} {rep : nd.Neighbour6}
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

private theorem countP_set_le_add_one {α : Type} (p : α → Bool) (l : List α) (idx : Nat)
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

private theorem slice_update_ok_bounds {α : Type} {n : Usize} (arr : Std.Array α n)
    (idx : Usize) (v : α) (sl : Slice α) (h : arr.to_slice.update idx v = ok sl) :
    idx.val < arr.val.length ∧ (arrayMutBack arr sl).val = arr.val.set idx.val v := by
  have hlt : idx.val < arr.val.length := by
    by_contra hge
    have hnone : arr.val[idx.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    unfold Slice.update at h
    simp [Slice.length, Array.val_to_slice, hge, hnone] at h
  have hlt_n : idx.val < n.val := by rw [← arr.property]; exact hlt
  obtain ⟨sl', hsl', hsl'v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec arr.to_slice idx v (by simp [Slice.length, Array.val_to_slice, arr.property]; exact hlt_n))
  rw [hsl', ok.injEq] at h; subst h
  have hb : sl'.val = arr.val.set idx.val v := by rw [hsl'v, slice_set_val, Array.val_to_slice]
  exact ⟨hlt, (arrayMutBack_val arr sl' (by rw [hb, List.length_set]; exact arr.property)).trans hb⟩

private theorem slice_index_mut_ok_bounds {α : Type} {n : Usize} (arr : Std.Array α n)
    (idx : Usize) (e : α) (back : α → Slice α)
    (h : arr.to_slice.index_mut_usize idx = ok (e, back)) :
    idx.val < arr.val.length ∧ arr.val[idx.val]? = some e ∧
    ∀ v, (arrayMutBack arr (back v)).val = arr.val.set idx.val v := by
  have hlt : idx.val < arr.val.length := by
    by_contra hge
    have hnone : arr.val[idx.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    unfold Slice.index_mut_usize Slice.index_usize at h
    simp [Slice.length, Array.val_to_slice, hge, hnone] at h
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

private theorem slice_index_ok_bounds {α : Type} {n : Usize} (arr : Std.Array α n)
    (idx : Usize) (e : α) (h : arr.to_slice.index_usize idx = ok e) :
    idx.val < arr.val.length ∧ arr.val[idx.val]? = some e := by
  have hlt : idx.val < arr.val.length := by
    by_contra hge
    have hnone : arr.val[idx.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    unfold Slice.index_usize at h
    simp [Slice.length, Array.val_to_slice, hge, hnone] at h
  have hlt_n : idx.val < n.val := by rw [← arr.property]; exact hlt
  obtain ⟨e', hi, he'⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec arr.to_slice idx (by simp [Slice.length, Array.val_to_slice, arr.property]; exact hlt_n))
  rw [hi, ok.injEq] at h; subst h
  refine ⟨hlt, ?_⟩
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq]
  simpa [Array.val_to_slice] using he'.symm

/-! ## Section 1: Small Frame-Preserving Helpers -/

private theorem owe_up_preserves_resCapInv {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) (hr : ResCapInv s) :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_len = s.owed_len := by
  unfold Link.owe_up Link.queue_up at h
  by_cases hlt : s.owed_up_len < OWED_UP
  · rw [ite_eq_left hlt] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨len1, hlen1, h⟩ := result_bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    have h16 : OWED_UP.val = 16 := by simp [OWED_UP]
    have hltv : s.owed_up_len.val < 16 := by change s.owed_up_len.val < OWED_UP.val at hlt; omega
    obtain ⟨r, hr_ok, hrv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := s.owed_up_len) (y := 1#usize) (by scalar_tac))
    rw [hr_ok, ok.injEq] at hlen1; subst hlen1
    have h1v : (1#usize).val = 1 := rfl
    refine ⟨⟨resolution_capacity_of_ordinary_length _ (by change r.val ≤ 16; omega), hr.2⟩, rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    exact ⟨hr, rfl, rfl, rfl⟩

private theorem pop_owed_fields {s s' : ArrayLink} {item : Owed} {k : Usize}
    (h : Link.pop_owed Mem s k = ok (item, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.owed_len.val + 1 = s.owed_len.val := by
  unfold Link.pop_owed at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨l1, hl1, h⟩ := result_bind_eq_ok h
  have hge1 : 1 ≤ s.owed_len.val := by
    by_contra hlt
    have h0 : s.owed_len = 0#usize := UScalar.eq_of_val_eq (by change s.owed_len.val = 0; omega)
    rw [h0] at hl1; simp [HSub.hSub, Sub.sub, UScalar.sub] at hl1
  obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  rw [hr, ok.injEq] at hl1; subst hl1
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  have h1v : (1#usize).val = 1 := rfl
  exact ⟨rfl, rfl, rfl, by dsimp only; omega⟩

private theorem owe_fields {s s' : ArrayLink} {item : Owed} {b : Bool}
    (h : Link.owe Mem s item = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  unfold Link.owe at h
  obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split_ifs at h
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

private theorem owe_nd_fields {s s' : ArrayLink} {out : ndwire.NdOut} {b : Bool}
    (h : discovery.Link.owe_nd Mem s out = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.owe_nd at h
  obtain ⟨bw, -, h⟩ := result_bind_eq_ok h
  cases bw with
  | true => simp only [↓reduceIte] at h; exact owe_fields h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

private theorem schedule_fields {s s' : ArrayLink} {t : U64}
    (h : Link.schedule Mem s t = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧ s'.owed_len = s.owed_len := by
  rw [schedule_spec, ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem note_ns_evicted_fields {s s' : ArrayLink} {w : When}
    (h : discovery.Link.note_ns_evicted Mem s w = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_up_len = s.owed_up_len ∧ s'.owed_len = s.owed_len := by
  rw [note_ns_evicted_spec, ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem unheld_fields {s s' : ArrayLink} {now : U64}
    (h : Link.unheld Mem s now = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  unfold Link.unheld at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split_ifs at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)

private theorem ask_at_fields {s s' : ArrayLink} {t : U64}
    (h : Link.ask_at Mem s t = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  unfold Link.ask_at at h
  split_ifs at h
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    split_ifs at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)
  · rw [Std.bind_ok] at h
    split_ifs at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩)

private theorem drop_router_cache {n n' : ArrayNd} {addr : U128}
    (h : nd.Nd.drop_router Mem n addr = ok n') : n'.cache = n.cache := by
  have hdests : nd.DESTS6 = 8#usize := by simp [nd.DESTS6]
  have hloop : ∀ (m : Nat) (x y : ArrayNd) (k : Usize),
      k.val ≤ 8 → 8 - k.val = m → nd.Nd.drop_router_loop x addr k = ok y → y.cache = x.cache := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm hl
      rw [nd.Nd.drop_router_loop.eq_1, hdests, ite_eq_right (show ¬ (k < 8#usize) by scalar_tac), ok.injEq] at hl
      rw [← hl]
    | succ m ih =>
      intro x y k hk hm hl
      have hlt : k < 8#usize := by scalar_tac
      rw [nd.Nd.drop_router_loop.eq_1, hdests, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      split_ifs at hl
      · obtain ⟨a, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hr, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        exact ih { x with dests := a } y r (by omega) (by omega) hl
      · obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hr, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        exact ih x y r (by omega) (by omega) hl
  unfold nd.Nd.drop_router at h
  split_ifs at h
  · rw [ok.injEq] at h; rw [← h]
  · exact hloop 8 n n' 0#usize (by decide) rfl h

private theorem set_dest_cache {n n' : ArrayNd} {dst hop : U128}
    (h : nd.Nd.set_dest Mem n dst hop = ok n') : n'.cache = n.cache := by
  unfold nd.Nd.set_dest at h
  split_ifs at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨n1, _⟩, hn1, h⟩ := result_bind_eq_ok h
    have h1 : n1.cache = n.cache := by
      split_ifs at hn1
      · obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
        obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
        rw [ok.injEq, Prod.mk.injEq] at hn1; rw [← hn1.1]
      · rw [ok.injEq, Prod.mk.injEq] at hn1; rw [← hn1.1]
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    rw [ok.injEq] at h; rw [← h]; exact h1

private theorem remove_router_fields {s s' : ArrayLink} {addr : U128}
    (h : discovery.Link.remove_router Mem s addr = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_up_len = s.owed_up_len ∧ s'.owed_len = s.owed_len := by
  obtain ⟨sr, hsr, hsr_eq, -, -⟩ := remove_router_spec s addr
  rw [hsr, ok.injEq] at h; subst h; rw [hsr_eq]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem router_lifetime_fields {s s' : ArrayLink} {now : U64} {r : U128} {lt : U16}
    (h : discovery.Link.router_lifetime Mem s now r lt = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd.cache = s.nd.cache ∧ s'.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.router_lifetime at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split_ifs at h
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    split_ifs at h
    · obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq] at h; rw [← h]
      exact ⟨rfl, by simpa using drop_router_cache hn1, rfl⟩
    · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨n1, _⟩, hn1, h⟩ := result_bind_eq_ok h
    have hn1_c : n1.cache = s.nd.cache := by
      split_ifs at hn1
      · obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
        obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
        obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
        obtain ⟨n2, hn2, hn1⟩ := result_bind_eq_ok hn1
        have hn2_c : n2.cache = s.nd.cache := by
          split_ifs at hn2
          · exact drop_router_cache hn2
          · rw [ok.injEq] at hn2; rw [← hn2]
        obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
        rw [ok.injEq, Prod.mk.injEq] at hn1; rw [← hn1.1]; exact hn2_c
      · rw [ok.injEq, Prod.mk.injEq] at hn1; rw [← hn1.1]
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    have hs := schedule_fields h
    exact ⟨hs.1, by rw [hs.2.1]; exact hn1_c, hs.2.2.1⟩

private theorem drop_owed_na_to_fields {s s' : ArrayLink} {dst : U128}
    (h : discovery.Link.drop_owed_na_to Mem s dst = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.drop_owed_na_to_loop Mem x dst sz k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.neighbours = x.neighbours ∧ y.nd = x.nd ∧ y.owed_up_len = x.owed_up_len := by
    intro m; induction m with
    | zero =>
      intro x y sz k hle hm hl
      rw [discovery.Link.drop_owed_na_to_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      exact ⟨hl.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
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
        exact ⟨hr.1.trans hp.1, hr.2.1.trans hp.2.1, hr.2.2.trans hp.2.2.1⟩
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
  rcases r with ⟨m, a, t, i, ab, t1, i1, n, t2, i2, i3, a1, i4, i5, i6, i7, w, i8⟩
  simp only [uncurry_apply_pair, ok.injEq] at h; subst h
  exact hloop s.owed_len.val s _ sl.len 0#usize (Nat.zero_le _) (by simp) hr

private theorem resolve_owed_na_fields {s s' : ArrayLink} {now : U64} {dst : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dst en = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len ∧ s'.owed_len.val ≤ s.owed_len.val := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (link : Std.Array U8 6#usize) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.resolve_owed_na_loop Mem x now dst link sz k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.neighbours = x.neighbours ∧ y.nd = x.nd ∧ y.owed_up_len = x.owed_up_len ∧ y.owed_len.val ≤ x.owed_len.val := by
    intro m; induction m with
    | zero =>
      intro x y link sz k hle hm hl
      rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      exact ⟨hl.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        by rw [hl.2.2.2.2.2.2.2.2.2.2.1]⟩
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
            exact ⟨hr.1.trans hp.1, hr.2.1.trans hp.2.1, hr.2.2.1.trans hp.2.2.1, by omega⟩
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
  · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, le_refl _⟩
  · obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
    rcases r with ⟨m, a, t, i, ab, t1, i1, n, t2, i2, i3, a1, i4, i5, i6, i7, w, i8⟩
    simp only [uncurry_apply_pair, ok.injEq] at h; subst h
    exact hloop s.owed_len.val s _ en.link sl.len 0#usize (Nat.zero_le _) (by simp) hr

private theorem expire_anycast_owed_fields {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem s now = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.expire_anycast_owed_loop Mem x now sz k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.neighbours = x.neighbours ∧ y.nd = x.nd ∧ y.owed_up_len = x.owed_up_len := by
    intro m; induction m with
    | zero =>
      intro x y sz k hle hm hl
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      exact ⟨hl.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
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
        exact ⟨hr.1.trans hp.1, hr.2.1.trans hp.2.1, hr.2.2.trans hp.2.2.1⟩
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
  rcases r with ⟨m, a, t, i, ab, t1, i1, n, t2, i2, i3, a1, i4, i5, i6, i7, w, i8⟩
  simp only [uncurry_apply_pair, ok.injEq] at h; subst h
  exact hloop s.owed_len.val s _ sl.len 0#usize (Nat.zero_le _) (by simp) hr

private theorem drop_oldest_unresolved_fields {s s' : ArrayLink} {addr : U128}
    (h : discovery.Link.drop_oldest_unresolved Mem s addr = ok s') :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  have hloop : ∀ (m : Nat) (k : Usize) (sz : Usize),
      s.owed_len.val - k.val ≤ m →
      discovery.Link.drop_oldest_unresolved_loop Mem s.medium s.address s.addresses s.addresses_len
        s.ipv4_broadcasts s.neighbours s.keep_ms s.nd s.owed s.owed_start s.owed_len
        s.owed_up s.owed_up_start s.owed_up_len s.now s.due s.unheld_since s.arp_due addr sz k = ok s' →
      s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
    intro m; induction m with
    | zero =>
      intro k sz hm hl
      have hge : ¬ (k < s.owed_len) := by intro hlt; have : k.val < s.owed_len.val := hlt; omega
      rw [discovery.Link.drop_oldest_unresolved_loop.eq_1, ite_eq_right hge, ok.injEq] at hl
      rw [← hl]; exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      intro k sz hm hl
      by_cases hlt : k < s.owed_len
      · rw [discovery.Link.drop_oldest_unresolved_loop.eq_1, ite_eq_left hlt] at hl
        obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨pend, -, hl⟩ := result_bind_eq_ok hl
        cases pend with
        | true =>
          simp only [↓reduceIte] at hl
          obtain ⟨⟨_, s1⟩, hpop, hl⟩ := result_bind_eq_ok hl
          simp only [uncurry_apply_pair, ok.injEq] at hl; subst hl
          have hp := pop_owed_fields hpop; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hl
          obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
          obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
          rw [hrok, ok.injEq] at hk1; subst hk1
          have h1v : (1#usize).val = 1 := rfl
          have hltv : k.val < s.owed_len.val := hlt
          exact ih r sz (by omega) hl
      · rw [discovery.Link.drop_oldest_unresolved_loop.eq_1, ite_eq_right hlt, ok.injEq] at hl
        rw [← hl]; exact ⟨rfl, rfl, rfl⟩
  unfold discovery.Link.drop_oldest_unresolved at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  exact hloop s.owed_len.val 0#usize sl.len (by simp) h

private theorem replace_pending_reply_fields {s s' : ArrayLink} {src : U128} {lrn : Option nd.Entry} {b : Bool}
    (h : discovery.Link.replace_pending_reply Mem s src lrn = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.replace_pending_reply at h
  split_ifs at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · cases lrn with
    | none =>
      dsimp only at h
      obtain ⟨s1, hd, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact drop_oldest_unresolved_fields hd
    | some en =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨s1, hd, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact drop_oldest_unresolved_fields hd
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        split_ifs at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
          · obtain ⟨s1, hd, h⟩ := result_bind_eq_ok h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact drop_oldest_unresolved_fields hd

private theorem refresh_deadlines_resCapInv {s s' : ArrayLink}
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
      simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at hl
      obtain ⟨n, -, hl⟩ := result_bind_eq_ok hl
      split_ifs at hl
      · obtain ⟨dl, -, hl⟩ := result_bind_eq_ok hl
        simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hl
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
  refine ⟨?_, ?_⟩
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
    exact hr.2 i j hi hj hne _ _ (List.getElem?_eq_getElem hi2) (List.getElem?_eq_getElem hj2) haz hbz

private theorem dad_timer_preserves_resCapInv {s s' : ArrayLink} {now : U64} {idx : Usize}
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

private theorem found_duplicate_preserves_resCapInv {s s' : ArrayLink} {idx : Usize}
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

private theorem finish_apply6_cache_update {s s' : ArrayLink} {now : U64} {at' : Usize} {p : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at' p = ok s') :
    s'.neighbours = s.neighbours ∧ s'.owed_up_len = s.owed_up_len ∧ s'.owed_len.val ≤ s.owed_len.val ∧ at'.val < 8 ∧
    ∃ p', s'.nd.cache.val = s.nd.cache.val.set at'.val p' ∧
      p'.address = p.address ∧ p'.entry = p.entry ∧ p'.failed = p.failed := by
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
  simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
  obtain ⟨sl3, hsl3, h⟩ := result_bind_eq_ok h
  obtain ⟨hat8, hc_val⟩ := slice_update_ok_bounds s.nd.cache at' _ sl3 hsl3
  rw [cache_len_8] at hat8
  obtain ⟨s_sch, hsch, h⟩ := result_bind_eq_ok h
  have hsch_f := schedule_fields hsch
  obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
  have hs2_f : s2.neighbours = s_sch.neighbours ∧ s2.nd = s_sch.nd ∧
      s2.owed_up_len = s_sch.owed_up_len ∧ s2.owed_len = s_sch.owed_len := by
    cases b1 with
    | true => simp only [↓reduceIte, ok.injEq] at hs2; subst hs2; exact ⟨rfl, rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
      exact schedule_fields hs2
  have hres := resolve_owed_na_fields h
  refine ⟨hres.1.trans (hs2_f.1.trans hsch_f.1), hres.2.2.1.trans (hs2_f.2.2.1.trans hsch_f.2.2.1),
    by have := hres.2.2.2; rw [hs2_f.2.2.2, hsch_f.2.2.2] at this; exact this, hat8,
    { p with since := i1, deadline := i2, sent := i3, want_ns := s1 }, ?_, rfl, rfl, rfl⟩
  rw [hres.2.1, hs2_f.2.1, hsch_f.2.1]; simpa using hc_val

private theorem place_eq_of_nodup {s : ArrayLink} {j : Nat} {nb : nd.Neighbour6} {addr : U128}
    (hnd : CacheNodup s) (hj : j < 8) (hread : s.nd.cache.val[j]? = some nb)
    (haddr : nb.address = addr) (hnz : addr ≠ 0#u128) :
    nd.Nd.place Mem s.nd addr = ok (UScalar.ofNat j (by scalar_tac)) := by
  obtain ⟨pl, hpl, hpl_le, _, hpl_lt, hpl_ge⟩ := place_spec s.nd addr
  have hlt : pl.val < 8 := by
    by_contra hge
    have h8 : pl.val = 8 := by omega
    exact hpl_ge hnz j (by omega) nb hread haddr
  obtain ⟨_, nb', hread', haddr'⟩ := hpl_lt hlt
  have hjeq : pl.val = j := by
    by_contra hne
    exact hnd pl.val j hlt hj hne nb' nb hread' hread (haddr' ▸ hnz) (haddr ▸ hnz) (haddr'.trans haddr.symm)
  rw [hpl]; congr 1; apply UScalar.eq_of_val_eq; simpa using hjeq

private theorem fail_resolution6_preserves_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    {j : Nat} {nb : nd.Neighbour6}
    (hr : ResCapInv s) (hj : j < 8) (hread : s.nd.cache.val[j]? = some nb)
    (hpend : isPendingNd nb = true) (haddr : nb.address = addr)
    (h : discovery.Link.fail_resolution6 Mem s now addr = ok s') :
    ResCapInv s' := by
  have hnz : addr ≠ 0#u128 := by
    unfold isPendingNd at hpend
    simp only [Bool.and_eq_true, bne_iff_ne] at hpend
    rw [← haddr]; exact hpend.1.1
  unfold discovery.Link.fail_resolution6 at h
  rw [up_capacity_spec, Std.bind_ok] at h
  obtain ⟨⟨b, s1⟩, hqu, h⟩ := result_bind_eq_ok h
  unfold Link.queue_up at hqu
  by_cases hlt32 : s.owed_up_len < 32#usize
  · rw [ite_eq_left hlt32] at hqu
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
    have hpl := place_eq_of_nodup hr.2 hj hread haddr hnz
    rw [show s2.nd = s.nd from hd.2.1, hpl, Std.bind_ok, cache_len_ok, Std.bind_ok] at h
    have hj_u : UScalar.ofNat j (by scalar_tac) < (8#usize) := by scalar_tac
    rw [ite_eq_left hj_u] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨dl, -, h⟩ := result_bind_eq_ok h
    simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
    obtain ⟨⟨en, back⟩, him, h_sched⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair] at h_sched
    obtain ⟨_, hread_en, hback⟩ := slice_index_mut_ok_bounds s.nd.cache (UScalar.ofNat j (by scalar_tac)) en back him
    have hidx_v : (UScalar.ofNat j (by scalar_tac) : Usize).val = j := by scalar_tac
    rw [hidx_v] at hread_en
    have hen_eq : en = nb := by rw [hread, Option.some.injEq] at hread_en; exact hread_en.symm
    subst en
    have hsch := schedule_fields h_sched
    have hc_val : s'.nd.cache.val = s.nd.cache.val.set j { nb with deadline := dl, failed := true } := by
      rw [hsch.2.1]; change (arrayMutBack s.nd.cache (back _)).val = _
      rw [hback, hidx_v]
    have hup_s' : s'.owed_up_len.val = s.owed_up_len.val + 1 := by
      rw [hsch.2.2.1, hd.2.2]; exact hlen1_v
    refine ⟨?_, cacheNodup_set_same_addr hr.2 hread hc_val rfl⟩
    apply hr.1.replace_nd hread (hsch.1.trans hd.1) hc_val
    have hf : isPendingNd { nb with deadline := dl, failed := true } = false := by
      simp [isPendingNd]
    rw [hup_s', hpend, hf]; simp
  · rw [ite_eq_right hlt32, ok.injEq, Prod.mk.injEq] at hqu
    rcases hqu with ⟨rfl, hs1⟩; subst hs1
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
    exact hr

/-- General capacity + `CacheNodup` preservation for `apply6` when `actions.queued ≠ .Unreachable`.
- Either every new `.Incomplete` entry already has a pending cache row for `addr` (capacity preserved directly),
- Or `s.owed_up_len + pendingArpCount s + pendingNdCount s < 32` (at most 1 new pending ND row added). -/
private theorem apply6_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {conf : discovery.Confirmed}
    (hr : ResCapInv s)
    (hno_unreach : actions.queued ≠ .Unreachable)
    (hroom : (∀ en, after = some en → en.reach = .Incomplete →
        ∃ j < 8, ∃ nb, s.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr) ∨
      s.owed_up_len.val + pendingArpCount s + pendingNdCount s < 32)
    (h : discovery.Link.apply6 Mem s now addr after actions conf = ok s') :
    ResCapInv s' ∧ s'.neighbours = s.neighbours ∧ s'.owed_up_len = s.owed_up_len ∧ s'.owed_len.val ≤ s.owed_len.val := by
  unfold discovery.Link.apply6 at h
  obtain ⟨b_rm, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hs1_f : s1.neighbours = s.neighbours ∧ s1.nd.cache = s.nd.cache ∧ s1.owed_up_len = s.owed_up_len ∧ s1.owed_len = s.owed_len := by
    cases b_rm with
    | true => simp only [↓reduceIte] at hs1; exact remove_router_fields hs1
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1; subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  have hr1 : ResCapInv s1 := resCapInv_frame hr hs1_f.1 hs1_f.2.1 (by rw [hs1_f.2.2.1])
  have hroom1 : (∀ en, after = some en → en.reach = .Incomplete →
      ∃ j < 8, ∃ nb, s1.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr) ∨
    s1.owed_up_len.val + pendingArpCount s1 + pendingNdCount s1 < 32 := by
    rcases hroom with h1 | h2
    · exact Or.inl (by rw [hs1_f.2.1]; exact h1)
    · right; unfold pendingArpCount pendingNdCount; rw [hs1_f.2.2.1, hs1_f.1, hs1_f.2.1]; exact h2
  cases hq : actions.queued with
  | Unreachable => exact absurd hq hno_unreach
  | Keep | Send =>
  simp only [hq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨pl, hpl, hpl_le, _, hpl_lt, hpl_ge⟩ := place_spec s1.nd addr
  rw [hpl, Std.bind_ok] at h
  cases after with
  | none =>
    dsimp only at h
    rw [cache_len_ok, Std.bind_ok] at h
    by_cases hlt : pl < 8#usize
    · rw [ite_eq_left hlt] at h
      simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨ev, hev, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hread⟩ := slice_index_ok_bounds s1.nd.cache pl ev hev
      obtain ⟨s2, hne, h⟩ := result_bind_eq_ok h
      have hne_f := note_ns_evicted_fields hne
      simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨sl2, hsl2, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hc_val⟩ := slice_update_ok_bounds s2.nd.cache pl nd.NO_NEIGHBOUR6 sl2 hsl2
      rw [ok.injEq] at h; subst h
      have hc_val' : (arrayMutBack s2.nd.cache sl2).val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
        rw [hc_val, hne_f.2.1]
      refine ⟨⟨?_, cacheNodup_set_zero hr1.2 hc_val'⟩, hne_f.1.trans hs1_f.1, hne_f.2.2.1.trans hs1_f.2.2.1,
        by change s2.owed_len.val ≤ s.owed_len.val; rw [hne_f.2.2.2, hs1_f.2.2.2]⟩
      apply hr1.1.replace_nd (after := { s2 with nd := { s2.nd with cache := arrayMutBack s2.nd.cache sl2 } }) hread hne_f.1 hc_val'
      rw [hne_f.2.2.1]; simp [isPendingNd, nd.NO_NEIGHBOUR6]
    · rw [ite_eq_right hlt, ok.injEq] at h; subst h
      exact ⟨hr1, hs1_f.1, hs1_f.2.2.1, by rw [hs1_f.2.2.2]⟩
  | some en =>
    dsimp only at h
    rw [cache_len_ok, Std.bind_ok] at h
    by_cases hpl8 : pl = 8#usize
    · rw [ite_eq_left hpl8] at h
      obtain ⟨v, hv, -, -, -⟩ := victim_spec s1.nd
      rw [hv, Std.bind_ok] at h
      by_cases hv8 : v = 8#usize
      · rw [ite_eq_left hv8, ok.injEq] at h; subst h
        exact ⟨hr1, hs1_f.1, hs1_f.2.2.1, by rw [hs1_f.2.2.2]⟩
      · rw [ite_eq_right hv8] at h
        simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at h
        obtain ⟨ev, hev, h⟩ := result_bind_eq_ok h
        obtain ⟨hvlt, hread_v⟩ := slice_index_ok_bounds s1.nd.cache v ev hev
        obtain ⟨s2, hne, h⟩ := result_bind_eq_ok h
        have hne_f : s2.neighbours = s1.neighbours ∧ s2.nd.cache = s1.nd.cache ∧ s2.owed_up_len = s1.owed_up_len ∧ s2.owed_len = s1.owed_len := by
          split_ifs at hne
          · exact note_ns_evicted_fields hne
          · rw [ok.injEq] at hne; subst hne; exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨⟨_, _, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
        obtain ⟨hs'n, hs'up, hs'ow, hv8lt, p', hc_val, hp'_a, hp'_e, hp'_f⟩ := finish_apply6_cache_update h
        have hc_val' : s'.nd.cache.val = s1.nd.cache.val.set v.val p' := by rw [hc_val, hne_f.2.1]
        have hnodup'' : CacheNodup s' := by
          by_cases hnz : addr = 0#u128
          · intro i j hi hj hne_ij a b ha hb haz hbz
            rw [hc_val'] at ha hb
            by_cases hi' : i = v.val
            · subst hi'; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hi), Option.some.injEq] at ha
              subst ha; exact absurd (hp'_a.trans hnz) haz
            · by_cases hj' : j = v.val
              · subst hj'; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hj), Option.some.injEq] at hb
                subst hb; exact absurd (hp'_a.trans hnz) hbz
              · rw [List.getElem?_set_ne (Ne.symm hi')] at ha
                rw [List.getElem?_set_ne (Ne.symm hj')] at hb
                exact hr1.2 i j hi hj hne_ij a b ha hb haz hbz
          · exact cacheNodup_set_fresh hr1.2 hc_val' (fun k hk8 _ nb hnb => hp'_a ▸ hpl_ge hnz k (by rw [hpl8]; exact hk8) nb hnb)
        have hcap' : ResolutionCapacity s' := by
          by_cases hinc : en.reach = .Incomplete
          · rcases hroom1 with h1 | h2
            · obtain ⟨j, hj, nb, hnb_r, hnb_p, hnb_a⟩ := h1 en rfl hinc
              have hnz : addr ≠ 0#u128 := by
                unfold isPendingNd at hnb_p; simp only [Bool.and_eq_true, bne_iff_ne] at hnb_p
                rw [← hnb_a]; exact hnb_p.1.1
              exfalso; exact hpl_ge hnz j (by rw [hpl8]; exact hj) nb hnb_r hnb_a
            · unfold ResolutionCapacity pendingArpCount pendingNdCount
              rw [hs'up, hne_f.2.2.1, hs'n, hne_f.1, hc_val']
              have hle1 := countP_set_le_add_one isPendingNd s1.nd.cache.val v.val p' (by rw [cache_len_8]; exact hv8lt)
              change s1.owed_up_len.val + pendingArpCount s1 + (s1.nd.cache.val.set v.val p').countP isPendingNd ≤ 32
              unfold pendingNdCount at h2; omega
          · apply hr1.1.replace_nd hread_v (hs'n.trans hne_f.1) hc_val'
            have hnp : isPendingNd p' = false := by
              unfold isPendingNd; rw [hp'_e]
              cases hrch : en.reach <;> simp [hrch] at hinc ⊢
            rw [hs'up, hne_f.2.2.1, hnp]; simp
        exact ⟨⟨hcap', hnodup''⟩, hs'n.trans (hne_f.1.trans hs1_f.1), hs'up.trans (hne_f.2.2.1.trans hs1_f.2.2.1),
          by rw [hne_f.2.2.2, hs1_f.2.2.2] at hs'ow; exact hs'ow⟩
    · rw [ite_eq_right hpl8] at h
      have hpl_lt8 : pl.val < 8 := by have : pl.val ≠ 8 := fun e => hpl8 (UScalar.eq_of_val_eq e); omega
      obtain ⟨haddr_nz, nb0, hread0, hnb0_a⟩ := hpl_lt hpl_lt8
      simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨cur, hcur, h⟩ := result_bind_eq_ok h
      obtain ⟨_, hread_cur⟩ := slice_index_ok_bounds s1.nd.cache pl cur hcur
      have hcur_eq : cur = nb0 := by rw [hread0, Option.some.injEq] at hread_cur; exact hread_cur.symm
      subst cur
      obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
      have hs2_eq : s2 = s1 := by
        simp only [hpl8, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs2
        exact hs2.symm
      subst s2
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := result_bind_eq_ok h; simp only [uncurry_apply_pair] at h
      obtain ⟨hs'n, hs'up, hs'ow, _, p', hc_val, hp'_a, hp'_e, hp'_f⟩ := finish_apply6_cache_update h
      have hnodup' : CacheNodup s' := cacheNodup_set_same_addr hr1.2 hread0 hc_val (hp'_a.trans hnb0_a.symm)
      have hcap' : ResolutionCapacity s' := by
        by_cases hinc : en.reach = .Incomplete
        · rcases hroom1 with h1 | h2
          · obtain ⟨j, hj, nb, hnb_r, hnb_p, hnb_a⟩ := h1 en rfl hinc
            have hjeq : j = pl.val := by
              by_contra hne
              exact hr1.2 j pl.val hj hpl_lt8 hne nb nb0 hnb_r hread0 (hnb_a ▸ haddr_nz) (hnb0_a ▸ haddr_nz) (hnb_a.trans hnb0_a.symm)
            subst hjeq
            have hnb_eq : nb = nb0 := by rw [hread0, Option.some.injEq] at hnb_r; exact hnb_r.symm
            subst hnb_eq
            apply hr1.1.replace_nd hread0 hs'n hc_val
            rw [hs'up, hnb_p]; cases isPendingNd p' <;> simp
          · unfold ResolutionCapacity pendingArpCount pendingNdCount
            rw [hs'up, hs'n, hc_val]
            have hle1 := countP_set_le_add_one isPendingNd s1.nd.cache.val pl.val p' (by rw [cache_len_8]; exact hpl_lt8)
            change s1.owed_up_len.val + pendingArpCount s1 + (s1.nd.cache.val.set pl.val p').countP isPendingNd ≤ 32
            unfold pendingNdCount at h2; omega
        · apply hr1.1.replace_nd hread0 hs'n hc_val
          have hnp : isPendingNd p' = false := by
            unfold isPendingNd; rw [hp'_e]
            cases hrch : en.reach <;> simp [hrch] at hinc ⊢
          rw [hs'up, hnp]; simp
      exact ⟨⟨hcap', hnodup'⟩, hs'n.trans hs1_f.1, hs'up.trans hs1_f.2.2.1,
        by rw [hs1_f.2.2.2] at hs'ow; exact hs'ow⟩

/-! ## Section 3: `neighbour_timer`, `timers`, `resolve6_now`, `resolve6`, `prune_owed` -/

private theorem neighbour_timer_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {j : Nat} {n n0 : nd.Neighbour6}
    (hr : ResCapInv s) (hj : j < 8) (hread : s.nd.cache.val[j]? = some n0)
    (haddr : n.address = n0.address) (hnz : n.address ≠ 0#u128)
    (hfl : n.failed = n0.failed) (hreach : n.entry.reach = n0.entry.reach)
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.neighbour_timer at h
  cases hnf : n.failed with
  | true =>
    simp only [hnf, ↓reduceIte] at h
    exact (apply6_resCapInv hr (by simp [nd.NO_ACTIONS]) (Or.inl fun _ hc => by cases hc) h).1
  | false =>
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h
    cases hrc : n.entry.reach with
    | Incomplete =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        unfold nd.nud_step nd.retrans_timeout at hnud
        simp only [hrc] at hnud
        split_ifs at hnud
        · obtain ⟨act', hact', hnud⟩ := result_bind_eq_ok hnud
          rw [ok.injEq, Prod.mk.injEq] at hnud; rcases hnud with ⟨rfl, rfl⟩
          have hpend : isPendingNd n0 = true := by
            unfold isPendingNd; rw [← haddr, ← hfl, ← hreach, hnf, hrc]
            simp [hnz]
          have hno_u : act'.queued ≠ .Unreachable := by
            unfold nd.soliciting at hact'; rw [ok.injEq] at hact'; subst hact'; simp [nd.NO_ACTIONS]
          exact (apply6_resCapInv hr hno_u (Or.inl fun _ _ _ => ⟨j, hj, n0, hread, hpend, haddr.symm⟩) h).1
        · rw [ok.injEq, Prod.mk.injEq] at hnud; rcases hnud with ⟨rfl, rfl⟩
          unfold discovery.Link.apply6 at h
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
          have hpend : isPendingNd n0 = true := by
            unfold isPendingNd; rw [← haddr, ← hfl, ← hreach, hnf, hrc]
            simp [hnz]
          exact fail_resolution6_preserves_resCapInv hr hj hread hpend haddr.symm h
      · rw [ok.injEq] at h; subst h; exact hr
    | Reachable =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        unfold nd.nud_step nd.in_state at hnud
        simp only [hrc, Std.bind_ok, ↓reduceIte, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hnud
        rcases hnud with ⟨rfl, rfl⟩
        exact (apply6_resCapInv hr (by simp [nd.NO_ACTIONS])
          (Or.inl fun _ heq hinc => by cases heq; simp at hinc) h).1
      · rw [ok.injEq] at h; subst h; exact hr
    | Stale =>
      simp only [hrc, ok.injEq] at h; subst h; exact hr
    | Delay =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        unfold nd.nud_step at hnud; simp only [hrc, Std.bind_ok, ↓reduceIte, uncurry_apply_pair] at hnud
        unfold nd.in_state nd.soliciting at hnud; simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq, uncurry_apply_pair] at hnud
        rcases hnud with ⟨rfl, rfl⟩
        exact (apply6_resCapInv hr (by simp [nd.NO_ACTIONS])
          (Or.inl fun _ heq hinc => by cases heq; simp at hinc) h).1
      · rw [ok.injEq] at h; subst h; exact hr
    | Probe =>
      simp only [hrc] at h
      obtain ⟨b, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        unfold nd.nud_step nd.retrans_timeout at hnud; simp only [hrc] at hnud
        split_ifs at hnud
        · obtain ⟨act', hact', hnud⟩ := result_bind_eq_ok hnud
          rw [ok.injEq, Prod.mk.injEq] at hnud; rcases hnud with ⟨rfl, rfl⟩
          have hno_u : act'.queued ≠ .Unreachable := by
            unfold nd.soliciting at hact'; rw [ok.injEq] at hact'; subst hact'; simp [nd.NO_ACTIONS]
          exact (apply6_resCapInv hr hno_u
            (Or.inl fun _ heq hinc => by cases heq; rw [hrc] at hinc; cases hinc) h).1
        · rw [ok.injEq, Prod.mk.injEq] at hnud; rcases hnud with ⟨rfl, rfl⟩
          exact (apply6_resCapInv hr (by simp [nd.NO_ACTIONS]) (Or.inl fun _ hc => by cases hc) h).1
      · rw [ok.injEq] at h; subst h; exact hr

private theorem timers_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    (hr : ResCapInv s) (h : discovery.Link.timers Mem s now = ok s') :
    ResCapInv s' := by
  have hloop0 : ∀ (m : Nat) (x y : ArrayLink) (k : Usize),
      k.val ≤ x.nd.own_len.val → x.nd.own_len.val - k.val = m → ResCapInv x →
      discovery.Link.timers_loop0 Mem x now k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd.own, y.nd.own_len, y.nd.cache, y.nd.routers, y.nd.base_reachable_ms, y.nd.reachable_ms,
         y.nd.retrans_ms, y.nd.cur_hop_limit, y.nd.link_mtu, y.nd.dad_transmits, y.nd.loopback,
         y.nd.solicitations, y.nd.solicit_at, y.nd.seed, y.nd.generation, y.nd.dests, y.nd.enabled,
         y.nd.enabled_at, y.nd.rs_delay, y.nd.last_rs, y.nd.ns_unheld, y.nd.dest_next, y.owed,
         y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len, y.now, y.due,
         y.unheld_since, y.arp_due) →
      ResCapInv y := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm hrx hl
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (show ¬ (k < x.nd.own_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      obtain ⟨neighbours, cache, owed⟩ :
          x.neighbours = y.neighbours ∧ x.nd.cache = y.nd.cache ∧
            x.owed_up_len = y.owed_up_len := by
        tauto
      exact resCapInv_frame hrx neighbours.symm cache.symm (by rw [← owed])
    | succ m ih =>
      intro x y k hk hm hrx hl
      have hlt : k < x.nd.own_len := by scalar_tac
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
      have hx1_r : ResCapInv x1 ∧ x1.nd.own_len = x.nd.own_len := by
        split_ifs at hx1
        · exact dad_timer_preserves_resCapInv hx1 hrx
        · rw [ok.injEq] at hx1; subst hx1; exact ⟨hrx, rfl⟩
      obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hrok, ok.injEq] at hk1; subst hk1
      have h1v : (1#usize).val = 1 := rfl
      exact ih x1 y r (by rw [hx1_r.2]; omega) (by rw [hx1_r.2]; omega) hx1_r.1 hl
  have hloop1 : ∀ (m : Nat) (x y : ArrayLink) (k : Usize),
      k.val ≤ 8 → 8 - k.val = m → ResCapInv x →
      discovery.Link.timers_loop1 Mem x now k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      ResCapInv y := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm hrx hl
      rw [discovery.Link.timers_loop1.eq_1, cache_len_ok, Std.bind_ok,
        ite_eq_right (show ¬ (k < 8#usize) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      exact resCapInv_frame hrx hl.2.2.2.2.2.1.symm (congrArg nd.Nd.cache hl.2.2.2.2.2.2.2.1.symm)
        (by rw [hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    | succ m ih =>
      intro x y k hk hm hrx hl
      have hlt : k < 8#usize := by scalar_tac
      rw [discovery.Link.timers_loop1.eq_1, cache_len_ok, Std.bind_ok, ite_eq_left hlt] at hl
      simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at hl
      obtain ⟨n, hn, hl⟩ := result_bind_eq_ok hl
      obtain ⟨hk8, hread_n⟩ := slice_index_ok_bounds x.nd.cache k n hn
      rw [cache_len_8] at hk8
      obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
      have hrx1 : ResCapInv x1 := by
        by_cases hnz : n.address ≠ 0#u128
        · have hbnz : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
          simp only [hbnz, ↓reduceIte] at hx1
          obtain ⟨⟨s1, b⟩, hs1, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
          split_ifs at hx1
          · simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hx1
            obtain ⟨⟨entry, back⟩, him, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨_, hread_e, hback⟩ := slice_index_mut_ok_bounds x.nd.cache k entry back him
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨⟨dl, bk⟩, hbk, hx1⟩ := result_bind_eq_ok hx1
            have hbk_id : bk = fun s3 => s3 := by
              split_ifs at hbk
              · obtain ⟨_, -, hbk⟩ := result_bind_eq_ok hbk
                obtain ⟨_, -, hbk⟩ := result_bind_eq_ok hbk
                rw [ok.injEq, Prod.mk.injEq] at hbk; exact hbk.2.symm
              · rw [ok.injEq, Prod.mk.injEq] at hbk; exact hbk.2.symm
            subst hbk_id
            simp only [uncurry_apply_pair, ok.injEq] at hx1; subst hx1
            refine ⟨hrx.1.replace_nd hread_e rfl (hback _) (by simp [isPendingNd]),
              cacheNodup_set_same_addr hrx.2 hread_e (hback _) rfl⟩
          · obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            split_ifs at hx1
            · exact neighbour_timer_preserves_resCapInv hrx hk8 hread_n rfl hnz rfl rfl hx1
            · rw [ok.injEq] at hx1; subst hx1; exact hrx
        · have hbnz : (n.address != 0#u128) = false := by rw [bne_eq_false_iff_eq]; exact Classical.not_not.mp hnz
          simp only [hbnz, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1; exact hrx
      obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hrok, ok.injEq] at hk1; subst hk1
      have h1v : (1#usize).val = 1 := rfl
      exact ih x1 y r (by omega) (by omega) hrx1 hl
  have hloop2 : ∀ (m : Nat) (x y : ArrayNd) (k : Usize),
      k.val ≤ 2 → 2 - k.val = m → discovery.Link.timers_loop2 Mem x now k = ok y → y.cache = x.cache := by
    intro m; induction m with
    | zero =>
      intro x y k hk hm hl
      rw [discovery.Link.timers_loop2.eq_1, routers_len_ok, Std.bind_ok,
        ite_eq_right (show ¬ (k < 2#usize) by scalar_tac), ok.injEq] at hl; rw [← hl]
    | succ m ih =>
      intro x y k hk hm hl
      have hlt : k < 2#usize := by scalar_tac
      rw [discovery.Link.timers_loop2.eq_1, routers_len_ok, Std.bind_ok, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r22, hr22, hl⟩ := result_bind_eq_ok hl
      rcases r22 with ⟨t, i1, t1, t2, i2, i3, i4, i5, i6, i7, l, i8, i9, i10, i11, a, e, i12, i13, w, w1, i14⟩
      have ht1 : t1 = x.cache := by
        split_ifs at hr22
        · obtain ⟨⟨_, _⟩, -, hr22⟩ := result_bind_eq_ok hr22
          obtain ⟨_, -, hr22⟩ := result_bind_eq_ok hr22
          obtain ⟨n1, hdrop, hr22⟩ := result_bind_eq_ok hr22
          obtain ⟨_, -, hr22⟩ := result_bind_eq_ok hr22
          simp only [ok.injEq, Prod.mk.injEq] at hr22
          rw [← hr22.2.2.1]; simpa using drop_router_cache hdrop
        · simp only [ok.injEq, Prod.mk.injEq] at hr22; exact hr22.2.2.1.symm
      obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
      obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hrok, ok.injEq] at hk1; subst hk1
      have h1v : (1#usize).val = 1 := rfl
      exact (ih _ y r (by omega) (by omega) hl).trans ht1
  unfold discovery.Link.timers at h
  obtain ⟨r0, hr0, h⟩ := result_bind_eq_ok h
  rcases r0 with ⟨m, a, t, i, a1, t1, i1, t2, i2, t3, t4, i3, i4, i5, i6, i7, i8, l, i9,
    i10, i11, i12, a2, e, i13, i14, w, w1, i15, t5, i16, i17, a3, i18, i19, i20, i21, w2, i22⟩
  let nd0 : ArrayNd := {
    own := t2, own_len := i2, cache := t3, routers := t4, base_reachable_ms := i3,
    reachable_ms := i4, retrans_ms := i5, cur_hop_limit := i6, link_mtu := i7,
    dad_transmits := i8, loopback := l, solicitations := i9, solicit_at := i10,
    seed := i11, generation := i12, dests := a2, enabled := e, enabled_at := i13,
    rs_delay := i14, last_rs := w, ns_unheld := w1, dest_next := i15 }
  let s0 : ArrayLink := {
    medium := m, address := a, addresses := t, addresses_len := i, ipv4_broadcasts := a1,
    neighbours := t1, keep_ms := i1, nd := nd0,
    owed := t5, owed_start := i16, owed_len := i17, owed_up := a3, owed_up_start := i18,
    owed_up_len := i19, now := i20, due := i21, unheld_since := w2, arp_due := i22 }
  have hrs0 : ResCapInv s0 := hloop0 s.nd.own_len.val s s0 0#usize (Nat.zero_le _) (by simp) hr hr0
  simp only [uncurry_apply_pair] at h
  obtain ⟨r1, hr1, h⟩ := result_bind_eq_ok h
  rcases r1 with ⟨m1, a4, t6, i23, a5, t7, i24, n, t8, i25, i26, a6, i27, i28, i29, i30, w3, i31⟩
  let s1 : ArrayLink := {
    medium := m1, address := a4, addresses := t6, addresses_len := i23, ipv4_broadcasts := a5,
    neighbours := t7, keep_ms := i24, nd := n, owed := t8, owed_start := i25, owed_len := i26,
    owed_up := a6, owed_up_start := i27, owed_up_len := i28, now := i29, due := i30,
    unheld_since := w3, arp_due := i31 }
  have hrs1 : ResCapInv s1 := hloop1 8 s0 s1 0#usize (by decide) rfl hrs0 hr1
  simp only [uncurry_apply_pair] at h
  obtain ⟨n1, hn1, h⟩ := result_bind_eq_ok h
  have hn1_c : n1.cache = n.cache := hloop2 2 n n1 0#usize (by decide) rfl hn1
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  exact resCapInv_frame hrs1 rfl hn1_c (le_refl _)

private theorem resolve6_now_preserves_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    (hr : ResCapInv s) (h : discovery.Link.resolve6_now Mem s now addr = ok s') :
    ResCapInv s' ∧ s'.owed_len.val ≤ s.owed_len.val := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  split_ifs at h
  · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
  · obtain ⟨pl, -, h⟩ := result_bind_eq_ok h
    rw [cache_len_ok, Std.bind_ok] at h
    split_ifs at h
    · simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨en, hen, h⟩ := result_bind_eq_ok h
      obtain ⟨hpl8, hread⟩ := slice_index_ok_bounds s.nd.cache pl en hen
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨bcr, hbcr, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
        | true =>
          simp only [↓reduceIte] at h
          rw [has_resolution_credit_spec s true (resCapInv_owed_up_len_le hr), ok.injEq, decide_eq_true_eq] at hbcr
          obtain ⟨s1, hne, h⟩ := result_bind_eq_ok h
          have hne_f := note_ns_evicted_fields hne
          simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨sl2, hsl2, h⟩ := result_bind_eq_ok h
          obtain ⟨_, hc_val⟩ := slice_update_ok_bounds s1.nd.cache pl nd.NO_NEIGHBOUR6 sl2 hsl2
          let s2 : ArrayLink := { s1 with nd := { s1.nd with cache := arrayMutBack s1.nd.cache sl2 } }
          have hc_val' : s2.nd.cache.val = s.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
            change (arrayMutBack s1.nd.cache sl2).val = _; rw [hc_val, hne_f.2.1]
          have hr2 : ResCapInv s2 := ⟨hr.1.replace_nd hread hne_f.1 hc_val' (by rw [hne_f.2.2.1]; simp [isPendingNd, nd.NO_NEIGHBOUR6]),
            cacheNodup_set_zero hr.2 hc_val'⟩
          have hroom2 : s2.owed_up_len.val + pendingArpCount s2 + pendingNdCount s2 < 32 := by
            have hcnt : pendingNdCount s2 ≤ pendingNdCount s := by
              unfold pendingNdCount; rw [hc_val']
              have hparts : s.nd.cache.val = s.nd.cache.val.take pl.val ++ en :: s.nd.cache.val.drop (pl.val + 1) := by
                have hget : s.nd.cache.val[pl.val]'hpl8 = en := by
                  have := List.getElem?_eq_getElem hpl8; rw [hread, Option.some.injEq] at this; exact this.symm
                conv_lhs => rw [← List.take_append_drop pl.val s.nd.cache.val, List.drop_eq_getElem_cons hpl8, hget]
              have htake : (s.nd.cache.val.take pl.val).length = pl.val := by
                rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpl8)]
              have hupd : s.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 =
                  s.nd.cache.val.take pl.val ++ nd.NO_NEIGHBOUR6 :: s.nd.cache.val.drop (pl.val + 1) := by
                conv_lhs => rw [hparts, List.set_append, htake, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, List.set_cons_zero]
              rw [hupd]; conv_rhs => rw [hparts]
              simp only [List.countP_append, List.countP_cons]
              have hzero : isPendingNd nd.NO_NEIGHBOUR6 = false := by simp [isPendingNd, nd.NO_NEIGHBOUR6]
              rw [hzero]
              cases hpe : isPendingNd en <;> simp
            have hnb2 : pendingArpCount s2 = pendingArpCount s := by unfold pendingArpCount; exact congrArg (fun x => x.val.countP isPendingArp) hne_f.1
            have hup2 : s2.owed_up_len = s.owed_up_len := hne_f.2.2.1
            have hlt32 := hbcr.2.2
            rw [hup2, hnb2]; omega
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          rw [cache_len_ok, Std.bind_ok] at h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact ⟨hr2, by change s1.owed_len.val ≤ _; rw [hne_f.2.2.2]⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split_ifs at h
            · rw [ok.injEq] at h; subst h; exact ⟨hr2, by change s1.owed_len.val ≤ _; rw [hne_f.2.2.2]⟩
            · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
              simp only [uncurry_apply_pair] at h
              have hno_u : act.queued ≠ .Unreachable := by
                unfold nd.nud_step nd.soliciting at hnud; simp [nd.NO_ACTIONS, Std.bind_ok] at hnud
                rw [← hnud.2]; simp [nd.NO_ACTIONS]
              have hap := apply6_resCapInv hr2 hno_u (Or.inr hroom2) h
              exact ⟨hap.1, by have := hap.2.2.2; change s'.owed_len.val ≤ s1.owed_len.val at this; rw [hne_f.2.2.2] at this; exact this⟩
      · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
    · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
      · obtain ⟨bcr, hbcr, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
        | true =>
          simp only [↓reduceIte] at h
          rw [has_resolution_credit_spec s true (resCapInv_owed_up_len_le hr), ok.injEq, decide_eq_true_eq] at hbcr
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split_ifs at h
            · rw [ok.injEq] at h; subst h; exact ⟨hr, le_refl _⟩
            · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              obtain ⟨⟨aft, act⟩, hnud, h⟩ := result_bind_eq_ok h
              simp only [uncurry_apply_pair] at h
              have hno_u : act.queued ≠ .Unreachable := by
                unfold nd.nud_step nd.soliciting at hnud; simp [nd.NO_ACTIONS, Std.bind_ok] at hnud
                rw [← hnud.2]; simp [nd.NO_ACTIONS]
              have hap := apply6_resCapInv hr hno_u (Or.inr hbcr.2.2) h
              exact ⟨hap.1, hap.2.2.2⟩

private theorem resolve6_preserves_resCapInv {s s' : ArrayLink} {now : U64} {addr : U128}
    (hr : ResCapInv s) (h : discovery.Link.resolve6 Mem s now addr = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨bmc, -, h⟩ := result_bind_eq_ok h
  by_cases hskip : (decide (addr = 0#u128) || decide (addr = 1#u128) || bmc) = true
  · rw [ite_eq_left hskip, ok.injEq] at h; subst h; exact hr
  · rw [ite_eq_right hskip] at h
    obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
    have hr1 : ResCapInv s1 := by
      by_cases hge : now >= s.due
      · rw [ite_eq_left hge] at hs1; exact timers_preserves_resCapInv hr hs1
      · rw [ite_eq_right hge, ok.injEq] at hs1; subst hs1; exact hr
    exact (resolve6_now_preserves_resCapInv hr1 h).1

private theorem prune_owed_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    (hr : ResCapInv s) (h : discovery.Link.prune_owed Mem s now = ok s') :
    ResCapInv s' := by
  have hloop0 : ∀ (m : Nat) (x y : ArrayLink) (sz k : Usize),
      x.owed_len.val - k.val ≤ m → ResCapInv x →
      discovery.Link.prune_owed_loop0 Mem x now sz k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      ResCapInv y := by
    intro m; induction m with
    | zero =>
      intro x y sz k hm hrx hl
      have hge : ¬ (k < x.owed_len) := by intro hlt; have : k.val < x.owed_len.val := hlt; omega
      rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right hge, ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      exact resCapInv_frame hrx hl.2.2.2.2.2.1.symm (congrArg nd.Nd.cache hl.2.2.2.2.2.2.2.1.symm)
        (by rw [hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    | succ m ih =>
      intro x y sz k hm hrx hl
      by_cases hlt : k < x.owed_len
      · rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_left hlt] at hl
        obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
        obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
        have hx1_r : ResCapInv x1 ∧ x1.owed_len.val ≤ x.owed_len.val := by
          cases item with
          | Arp _ => simp only [ok.injEq] at hx1; subst hx1; exact ⟨hrx, le_refl _⟩
          | Nd _ =>
            dsimp only at hx1
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            split_ifs at hx1
            · exact resolve6_now_preserves_resCapInv hrx hx1
            · rw [ok.injEq] at hx1; subst hx1; exact ⟨hrx, le_refl _⟩
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        obtain ⟨r, hrok, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hrok, ok.injEq] at hk1; subst hk1
        have h1v : (1#usize).val = 1 := rfl
        have hltv : k.val < x.owed_len.val := hlt
        exact ih x1 y sz r (by omega) hx1_r.1 hl
      · rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right hlt, ok.injEq] at hl
        simp only [Prod.mk.injEq] at hl
        exact resCapInv_frame hrx hl.2.2.2.2.2.1.symm (congrArg nd.Nd.cache hl.2.2.2.2.2.2.2.1.symm)
          (by rw [hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
  unfold discovery.Link.prune_owed at h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hr1 : ResCapInv s1 := by
    split_ifs at hs1
    · exact timers_preserves_resCapInv hr hs1
    · rw [ok.injEq] at hs1; subst hs1; exact hr
  obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
  have he2 := expire_anycast_owed_fields hs2
  have hr2 : ResCapInv s2 := resCapInv_frame hr1 he2.1 (congrArg nd.Nd.cache he2.2.1) (by rw [he2.2.2])
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨r, hr0, h⟩ := result_bind_eq_ok h
  rcases r with ⟨m, a, t, i, a1, t1, i1, n, t2, i2, i3, a2, i4, i5, i6, i7, w, i8⟩
  let s3 : ArrayLink := {
    medium := m, address := a, addresses := t, addresses_len := i, ipv4_broadcasts := a1,
    neighbours := t1, keep_ms := i1, nd := n, owed := t2, owed_start := i2, owed_len := i3,
    owed_up := a2, owed_up_start := i4, owed_up_len := i5, now := i6, due := i7,
    unheld_since := w, arp_due := i8 }
  have hr3 : ResCapInv s3 := hloop0 s2.owed_len.val s2 s3 sl.len 0#usize (by simp) hr2 hr0
  simp only [uncurry_apply_pair] at h
  obtain ⟨t3, -, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  exact resCapInv_frame hr3 rfl rfl (le_refl _)

/-! ## Section 4: ND Receive (`discovery`) and ARP (`learn`, `arp`, `arp_frame`) -/

private theorem entry_some_pending {s : ArrayLink} {addr : U128} {b : nd.Entry}
    (h : nd.Nd.entry Mem s.nd addr = ok (some b)) (hinc : b.reach = .Incomplete) :
    ∃ j < 8, ∃ nb, s.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = addr := by
  obtain ⟨oe, hoe, hsome, -⟩ := LinkLayerNdWire.nd_entry_spec s.nd addr
  rw [h, ok.injEq] at hoe; subst hoe
  obtain ⟨hnz, j, hj, nb, hread, haddr, hen, hnf⟩ := hsome b rfl
  refine ⟨j, hj, nb, hread, ?_, haddr⟩
  unfold isPendingNd; rw [haddr, hnf, hen, hinc]; simp [hnz]

private theorem advertised_preserves_resCapInv {s s' : ArrayLink} {now : U64} {target : U128}
    {flags : Bool × Bool × Bool} {tlla : Option (Std.Array U8 6#usize)}
    (hr : ResCapInv s) (h : discovery.Link.advertised Mem s now target flags tlla = ok s') :
    ResCapInv s' := by
  have hna : ∀ (r sol ov : Bool) (hcf : Result discovery.Confirmed) (happly : (do
      let before ← nd.Nd.entry Mem s.nd target
      let (after1, actions) ← nd.na_update r sol ov tlla before
      let confirmed ← hcf
      discovery.Link.apply6 Mem s now target after1 actions confirmed) = ok s'), ResCapInv s' := by
    intro r sol ov hcf h1
    obtain ⟨before, hbef, h1⟩ := result_bind_eq_ok h1
    obtain ⟨⟨aft, act⟩, hupd, h1⟩ := result_bind_eq_ok h1
    obtain ⟨conf, -, h1⟩ := result_bind_eq_ok h1
    have hprops : act.queued ≠ .Unreachable ∧
        (∀ en, aft = some en → en.reach = .Incomplete → ∃ b, before = some b ∧ b.reach = .Incomplete) := by
      unfold nd.na_update at hupd
      cases before with
      | none =>
        rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
        exact ⟨by simp [nd.NO_ACTIONS], fun _ hc => by cases hc⟩
      | some b =>
        dsimp only at hupd
        obtain ⟨⟨ir, _⟩, -, hupd⟩ := result_bind_eq_ok hupd; simp only [uncurry_apply_pair] at hupd
        obtain ⟨rtrs, -, hupd⟩ := result_bind_eq_ok hupd
        obtain ⟨⟨rc, b1⟩, hrc, hupd⟩ := result_bind_eq_ok hupd; simp only [uncurry_apply_pair] at hupd
        cases hbrc : b.reach with
        | Incomplete =>
          rw [hbrc, ok.injEq, Prod.mk.injEq] at hrc; rcases hrc with ⟨rfl, rfl⟩
          simp only [↓reduceIte] at hupd
          unfold nd.na_incomplete at hupd
          cases tlla with
          | none =>
            rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨by simp [nd.NO_ACTIONS], fun _ _ _ => ⟨b, rfl, hbrc⟩⟩
          | some _ =>
            dsimp only at hupd
            obtain ⟨rch, -, hupd⟩ := result_bind_eq_ok hupd
            obtain ⟨_, -, hupd⟩ := result_bind_eq_ok hupd
            rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨(by intro hc; cases hc), fun _ _ _ => ⟨b, rfl, hbrc⟩⟩
        | Reachable | Stale | Delay | Probe =>
          rw [hbrc, ok.injEq, Prod.mk.injEq] at hrc; rcases hrc with ⟨rfl, rfl⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hupd
          unfold nd.na_complete at hupd
          obtain ⟨⟨en1, ch1⟩, hen1, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          have hen1_r : en1.reach = b.reach := by
            cases tlla with
            | none => rw [ok.injEq, Prod.mk.injEq] at hen1; rw [← hen1.1]; exact hbrc.symm
            | some _ =>
              dsimp only at hen1; obtain ⟨_, -, hen1⟩ := result_bind_eq_ok hen1
              rw [ok.injEq, Prod.mk.injEq] at hen1; rw [← hen1.1]; exact hbrc.symm
          obtain ⟨⟨en2, _⟩, hen2, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          have hen2_r : en2.reach = b.reach := by
            cases tlla <;> (rw [ok.injEq, Prod.mk.injEq] at hen2; rw [← hen2.1]; exact hen1_r)
          obtain ⟨act1, hact1, hupd⟩ := result_bind_eq_ok hupd
          have hno_u : act1.queued ≠ .Unreachable := by
            by_cases hcnd : ((¬ ov) && ch1) = true
            · rw [ite_eq_left hcnd, ok.injEq] at hact1; subst hact1; simp [nd.NO_ACTIONS]
            · rw [ite_eq_right hcnd, ok.injEq] at hact1; subst hact1; intro hc; cases hc
          obtain ⟨⟨_, rch⟩, hrch, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          have hrch_ni : rch ≠ .Incomplete := by
            by_cases hcnd : ((¬ ov) && ch1) = true
            · rw [ite_eq_left hcnd] at hrch
              obtain ⟨⟨r1, b2⟩, hr1, hrch⟩ := result_bind_eq_ok hrch
              simp only [uncurry_apply_pair] at hrch
              have hr1_eq : r1 = en2.reach := by
                cases h2 : en2.reach <;> rw [h2] at hr1 <;> (rw [ok.injEq, Prod.mk.injEq] at hr1; exact hr1.1.symm)
              obtain ⟨r2, hr2, hrch⟩ := result_bind_eq_ok hrch
              rw [ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2]
              cases b2 with
              | true => simp only [↓reduceIte, ok.injEq] at hr2; subst hr2; intro hc; cases hc
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hr2; subst hr2; rw [hr1_eq, hen2_r, hbrc]; intro hc; cases hc
            · rw [ite_eq_right hcnd] at hrch
              cases sol with
              | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2]; intro hc; cases hc
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hrch
                cases ch1 with
                | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2]; intro hc; cases hc
                | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hrch; rw [← hrch.2, hen2_r, hbrc]; intro hc; cases hc
          obtain ⟨⟨_, _⟩, -, hupd⟩ := result_bind_eq_ok hupd
          simp only [uncurry_apply_pair] at hupd
          split_ifs at hupd
          · rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨hno_u, fun _ heq hinc => by cases heq; exact absurd hinc hrch_ni⟩
          · obtain ⟨_, -, hupd⟩ := result_bind_eq_ok hupd
            rw [ok.injEq, Prod.mk.injEq] at hupd; rcases hupd with ⟨rfl, rfl⟩
            exact ⟨hno_u, fun _ heq hinc => by cases heq; exact absurd hinc hrch_ni⟩
    exact (apply6_resCapInv hr hprops.1 (Or.inl fun en heq hinc => by
      obtain ⟨b, hb, hbinc⟩ := hprops.2 en heq hinc
      exact entry_some_pending (hb ▸ hbef) hbinc) h1).1
  unfold discovery.Link.advertised at h
  obtain ⟨at', -, h⟩ := result_bind_eq_ok h
  rcases flags with ⟨r, sol, ov⟩
  by_cases hlt : at' < s.nd.own_len
  · rw [ite_eq_left hlt] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, b0⟩, -, h⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases b0 with
    | true => simp only [↓reduceIte] at h; exact found_duplicate_preserves_resCapInv h hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | true => simp only [↓reduceIte, ok.injEq] at h; subst h; exact hr
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hna r sol ov _ h
  · rw [ite_eq_right hlt] at h; exact hna r sol ov _ h

private theorem reclaim_unready_owed_fields {s s' : ArrayLink} {now : U64} {admitted : Bool}
    (h : discovery.Link.reclaim_unready_owed Mem s now = ok (admitted, s')) :
    s'.neighbours = s.neighbours ∧ s'.nd = s.nd ∧ s'.owed_up_len = s.owed_up_len := by
  unfold discovery.Link.reclaim_unready_owed at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  by_cases hlt : s.owed_len < sl.len
  · rw [ite_eq_left hlt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt] at h
    obtain ⟨i1, -, h⟩ := result_bind_eq_ok h
    by_cases h1 : i1 < s.owed_len
    · rw [ite_eq_left h1, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right h1] at h
      by_cases hdue : now ≥ s.due
      · rw [ite_eq_left hdue] at h
        obtain ⟨i2, -, h⟩ := result_bind_eq_ok h
        by_cases h2 : i2 > 0#usize
        · rw [ite_eq_left h2, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
        · rw [ite_eq_right h2] at h
          obtain ⟨⟨_, s1⟩, hpop, h⟩ := result_bind_eq_ok h
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          let hf := pop_owed_fields hpop; exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
      · rw [ite_eq_right hdue] at h
        obtain ⟨⟨_, s1⟩, hpop, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        let hf := pop_owed_fields hpop; exact ⟨hf.1, hf.2.1, hf.2.2.1⟩

private theorem solicited_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {env : ndwire.Envelope} {target : U128} {slla : Option (Std.Array U8 6#usize)}
    (hr : ResCapInv s) (h : discovery.Link.solicited Mem s now env target slla = ok s') :
    ResCapInv s' := by
  have hns_props : ∀ (bef aft : Option nd.Entry), nd.ns_learn env.source slla bef = ok aft →
      ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
    intro bef aft hlrn en heq hinc
    unfold nd.ns_learn at hlrn
    split_ifs at hlrn
    · rw [ok.injEq] at hlrn; subst hlrn; exact ⟨en, heq, hinc⟩
    · cases slla with
      | none => rw [ok.injEq] at hlrn; subst hlrn; exact ⟨en, heq, hinc⟩
      | some _ =>
        cases bef with
        | none => rw [ok.injEq] at hlrn; subst hlrn; cases heq; cases hinc
        | some b =>
          dsimp only at hlrn
          obtain ⟨_, -, hlrn⟩ := result_bind_eq_ok hlrn
          split_ifs at hlrn
          · rw [ok.injEq] at hlrn; rw [← hlrn] at heq; cases heq; exact ⟨en, rfl, hinc⟩
          · rw [ok.injEq] at hlrn; rw [← hlrn] at heq; cases heq; cases hinc
  have hreply : ∀ (s1 : ArrayLink) (anyc : Bool) (aw : When) (drop : U128 → Result ArrayLink),
      ResCapInv s1 →
      (∀ d x, drop d = ok x → ResCapInv x) →
      (do
        let reply ← nd.na_reply false s1.address env.source env.destination target anyc false true
        let (self3, to1, target_link) ←
          if reply.destination = nd.ALL_NODES then do
            let to2 ← nd.group_link nd.ALL_NODES
            ok (s1, to2, ndwire.TargetLink.Known)
          else do
            let o ← nd.Nd.resolved Mem s1.nd reply.destination
            match o with
            | none =>
              let self4 ← drop reply.destination
              let self5 ← discovery.Link.resolve6 Mem self4 now reply.destination
              ok (self5, Array.repeat 6#usize 0#u8, ndwire.TargetLink.Resolve)
            | some link => ok (s1, link, ndwire.TargetLink.Known)
        let option ← if core.option.Option.is_some reply.tlla then ok ndwire.LinkOption.Target else ok ndwire.LinkOption.Nothing
        let (_, self4) ← discovery.Link.owe_nd Mem self3
          { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target,
            source := target, destination := reply.destination, «to» := to1, option,
            anycast_at := aw, target_link }
        ok self4) = ok s' → ResCapInv s' := by
    intro s1 anyc aw drop hr1 hdrop h1
    obtain ⟨reply, -, h1⟩ := result_bind_eq_ok h1
    obtain ⟨⟨s3, _, _⟩, hs3, h1⟩ := result_bind_eq_ok h1
    have hr3 : ResCapInv s3 := by
      split_ifs at hs3
      · obtain ⟨_, -, hs3⟩ := result_bind_eq_ok hs3
        rw [ok.injEq, Prod.mk.injEq] at hs3; rw [← hs3.1]; exact hr1
      · obtain ⟨o, -, hs3⟩ := result_bind_eq_ok hs3
        cases o with
        | none =>
          dsimp only at hs3
          obtain ⟨s4, hs4, hs3⟩ := result_bind_eq_ok hs3
          have hr4 : ResCapInv s4 := hdrop reply.destination s4 hs4
          obtain ⟨s5, hs5, hs3⟩ := result_bind_eq_ok hs3
          rw [ok.injEq, Prod.mk.injEq] at hs3; rw [← hs3.1]
          exact resolve6_preserves_resCapInv hr4 hs5
        | some _ => rw [ok.injEq, Prod.mk.injEq] at hs3; rw [← hs3.1]; exact hr1
    simp only [uncurry_apply_pair] at h1
    obtain ⟨_, -, h1⟩ := result_bind_eq_ok h1
    obtain ⟨⟨_, s4⟩, how, h1⟩ := result_bind_eq_ok h1
    simp only [uncurry_apply_pair, ok.injEq] at h1; subst h1
    have ho := owe_nd_fields how
    exact resCapInv_frame hr3 ho.1 (congrArg nd.Nd.cache ho.2.1) (by rw [ho.2.2])
  unfold discovery.Link.solicited at h
  obtain ⟨at', -, h⟩ := result_bind_eq_ok h
  by_cases heq : at' = s.nd.own_len
  · rw [ite_eq_left heq, ok.injEq] at h; subst h; exact hr
  · rw [ite_eq_right heq] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨own, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, b0⟩, -, h⟩ := result_bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | true => simp only [↓reduceIte] at h; exact found_duplicate_preserves_resCapInv h (resCapInv_frame hr rfl rfl (le_refl _))
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact resCapInv_frame hr rfl rfl (le_refl _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact hr
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨o_adm, s_adm⟩, hadm, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        have hadm_props : ResCapInv s_adm ∧
            (∀ full aft, o_adm = some (full, aft) →
              ∀ en, aft = some en → en.reach = .Incomplete →
              ∃ j < 8, ∃ nb, s_adm.nd.cache.val[j]? = some nb ∧ isPendingNd nb = true ∧ nb.address = env.source) := by
          unfold discovery.Link.admit_solicited at hadm
          obtain ⟨_, -, hadm⟩ := result_bind_eq_ok hadm
          obtain ⟨s1, hs1, hadm⟩ := result_bind_eq_ok hadm
          have hr1 : ResCapInv s1 := by
            split_ifs at hs1
            · exact prune_owed_preserves_resCapInv hr hs1
            · rw [ok.injEq] at hs1; subst hs1; exact hr
          obtain ⟨bef, hbef, hadm⟩ := result_bind_eq_ok hadm
          obtain ⟨aft, haft, hadm⟩ := result_bind_eq_ok hadm
          obtain ⟨sl1, -, hadm⟩ := result_bind_eq_ok hadm
          by_cases hfull : s1.owed_len = sl1.len
          · rw [ite_eq_left hfull] at hadm
            obtain ⟨⟨b_rep, s2⟩, hrep, hadm⟩ := result_bind_eq_ok hadm
            have hr2_f := replace_pending_reply_fields hrep
            have hr2 : ResCapInv s2 := resCapInv_frame hr1 hr2_f.1 (congrArg nd.Nd.cache hr2_f.2.1) (by rw [hr2_f.2.2])
            simp only [uncurry_apply_pair] at hadm
            cases b_rep with
            | true =>
              simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hadm
              rcases hadm with ⟨rfl, rfl⟩
              refine ⟨hr2, fun _ _ hopt en heq hinc => ?_⟩
              cases hopt
              obtain ⟨b, hb, hbinc⟩ := hns_props bef aft haft en heq hinc
              rw [hr2_f.2.1]
              exact entry_some_pending (hb ▸ hbef) hbinc
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hadm
              obtain ⟨⟨b_rec, s3⟩, hrec, hadm⟩ := result_bind_eq_ok hadm
              have hr3_f := reclaim_unready_owed_fields hrec
              have hr3 : ResCapInv s3 := resCapInv_frame hr2 hr3_f.1 (congrArg nd.Nd.cache hr3_f.2.1) (by rw [hr3_f.2.2])
              simp only [uncurry_apply_pair] at hadm
              cases b_rec with
              | true =>
                simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hadm
                rcases hadm with ⟨rfl, rfl⟩
                refine ⟨hr3, fun _ _ hopt en heq hinc => ?_⟩
                cases hopt
                obtain ⟨b, hb, hbinc⟩ := hns_props bef aft haft en heq hinc
                rw [hr3_f.2.1, hr2_f.2.1]
                exact entry_some_pending (hb ▸ hbef) hbinc
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hadm
                rcases hadm with ⟨rfl, rfl⟩
                exact ⟨hr3, fun _ _ hopt => by cases hopt⟩
          · rw [ite_eq_right hfull, ok.injEq, Prod.mk.injEq] at hadm
            rcases hadm with ⟨rfl, rfl⟩
            refine ⟨hr1, fun _ _ hopt en heq hinc => ?_⟩
            cases hopt
            obtain ⟨b, hb, hbinc⟩ := hns_props bef aft haft en heq hinc
            exact entry_some_pending (hb ▸ hbef) hbinc
        cases o_adm with
        | none => rw [ok.injEq] at h; subst h; exact hadm_props.1
        | some p =>
          rcases p with ⟨full, aft⟩
          obtain ⟨s2, hap, h⟩ := result_bind_eq_ok h
          have hr2 : ResCapInv s2 :=
            (apply6_resCapInv hadm_props.1 (by simp [nd.NO_ACTIONS])
              (Or.inl fun en heq hinc => hadm_props.2 full aft rfl en heq hinc) hap).1
          cases full with
          | true =>
            cases hac : own.anycast <;> (
              simp only [hac, ↓reduceIte, Bool.false_eq_true] at h
              exact hreply s2 _ _ (fun _ => ok s2) hr2 (fun _ _ hx => by rw [ok.injEq] at hx; subst hx; exact hr2) h)
          | false =>
            cases hac : own.anycast <;> (
              simp only [hac, ↓reduceIte, Bool.false_eq_true] at h
              exact hreply s2 _ _ (fun d => discovery.Link.drop_oldest_unresolved Mem s2 d) hr2
                (fun d x hx => by have hd := drop_oldest_unresolved_fields hx; exact resCapInv_frame hr2 hd.1 (congrArg nd.Nd.cache hd.2.1) (by rw [hd.2.2])) h)

private theorem router_advertised_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {env : ndwire.Envelope} {rd : ndwire.Read}
    (hr : ResCapInv s) (h : discovery.Link.router_advertised Mem s now env rd = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.router_advertised at h
  cases hhdr : rd.header with
  | RouterSolicitation | NeighborSolicitation _ | NeighborAdvertisement _ _ _ _ | Redirect _ _ =>
    simp only [hhdr, ok.injEq] at h; subst h; exact hr
  | RouterAdvertisement _ _ _ _ _ _ =>
    simp only [hhdr] at h
    obtain ⟨bef, hbef, h⟩ := result_bind_eq_ok h
    obtain ⟨aft, haft, h⟩ := result_bind_eq_ok h
    have hra : ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
      intro en heq hinc
      unfold nd.ra_learn at haft
      cases bef with
      | none =>
        cases hs : rd.slla <;> (simp only [hs, ok.injEq] at haft; rw [← haft] at heq; cases heq; try cases hinc)
      | some b =>
        cases hs : rd.slla with
        | none => simp only [hs, ok.injEq] at haft; rw [← haft] at heq; cases heq; exact ⟨b, rfl, hinc⟩
        | some _ =>
          simp only [hs] at haft
          obtain ⟨_, -, haft⟩ := result_bind_eq_ok haft
          split_ifs at haft
          · rw [ok.injEq] at haft; rw [← haft] at heq; cases heq; exact ⟨b, rfl, hinc⟩
          · rw [ok.injEq] at haft; rw [← haft] at heq; cases heq; cases hinc
    obtain ⟨s1, hap, h⟩ := result_bind_eq_ok h
    have hr1 : ResCapInv s1 := (apply6_resCapInv hr (by simp [nd.NO_ACTIONS]) (Or.inl fun en heq hinc => by
      obtain ⟨b, hb, hbinc⟩ := hra en heq hinc
      exact entry_some_pending (hb ▸ hbef) hbinc) hap).1
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨r22, hr22, h⟩ := result_bind_eq_ok h
    rcases r22 with ⟨t, i1, t1, t2, i2, i3, i4, i5, i6, i7, l, i8, i9, i10, i11, a, e, i12, i13, w, w1, i14⟩
    have ht1 : t1 = s1.nd.cache := by
      split_ifs at hr22
      · obtain ⟨⟨_, n⟩, hsr, hr22⟩ := result_bind_eq_ok hr22
        have hnc : n.cache = s1.nd.cache := by
          unfold nd.Nd.sample_reachable at hsr
          obtain ⟨⟨_, _⟩, -, hsr⟩ := result_bind_eq_ok hsr
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hsr; rw [← hsr.2]
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hr22
        rw [← hr22.2.2.1]; exact hnc
      · simp only [ok.injEq, Prod.mk.injEq] at hr22; exact hr22.2.2.1.symm
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
    have hr2 : ResCapInv s2 := by
      split_ifs at hs2
      · obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
        obtain ⟨⟨_, s3⟩, howe, hs2⟩ := result_bind_eq_ok hs2
        simp only [uncurry_apply_pair, ok.injEq] at hs2; subst hs2
        exact (owe_up_preserves_resCapInv howe (resCapInv_frame hr1 rfl ht1 (le_refl _))).1
      · rw [ok.injEq] at hs2; subst hs2; exact resCapInv_frame hr1 rfl ht1 (le_refl _)
    obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
    have hrl := router_lifetime_fields hs3
    have hr3 : ResCapInv s3 := resCapInv_frame hr2 hrl.1 hrl.2.1 (by rw [hrl.2.2])
    obtain ⟨s4, hs4, h⟩ := result_bind_eq_ok h
    have hr4 : ResCapInv s4 := by
      split_ifs at hs4 <;> (rw [ok.injEq] at hs4; subst hs4; exact resCapInv_frame hr3 rfl rfl (le_refl _))
    split_ifs at h
    · obtain ⟨s5, hs5, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq] at h; subst h
      exact resCapInv_frame (refresh_deadlines_resCapInv hs5 hr4) rfl rfl (le_refl _)
    · rw [ok.injEq] at h; subst h; exact hr4

private theorem redirected_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {target dst : U128} {tlla : Option (Std.Array U8 6#usize)}
    (hr : ResCapInv s) (h : discovery.Link.redirected Mem s now target dst tlla = ok s') :
    ResCapInv s' := by
  unfold discovery.Link.redirected at h
  obtain ⟨bef, hbef, h⟩ := result_bind_eq_ok h
  obtain ⟨aft, haft, h⟩ := result_bind_eq_ok h
  have hred : ∀ en, aft = some en → en.reach = .Incomplete → ∃ b, bef = some b ∧ b.reach = .Incomplete := by
    intro en heq hinc
    unfold nd.redirect_learn at haft
    cases bef with
    | none =>
      cases tlla with
      | none => rw [ok.injEq] at haft; subst haft; cases heq
      | some _ => split_ifs at haft <;> (rw [ok.injEq] at haft; subst haft; cases heq; cases hinc)
    | some b =>
      dsimp only at haft
      obtain ⟨⟨en1, rtr⟩, hen1, haft1⟩ := result_bind_eq_ok haft
      simp only [uncurry_apply_pair] at haft1
      have hen1_eq : en1 = b := by split_ifs at hen1 <;> (rw [ok.injEq, Prod.mk.injEq] at hen1; exact hen1.1.symm)
      subst en1
      cases tlla with
      | none =>
        dsimp only at haft1
        rw [ok.injEq] at haft1; rw [← haft1] at heq; cases heq; exact ⟨b, rfl, hinc⟩
      | some _ =>
        dsimp only at haft1
        obtain ⟨bh, -, haft1⟩ := result_bind_eq_ok haft1
        cases bh with
        | true => simp only [↓reduceIte, ok.injEq] at haft1; rw [← haft1] at heq; cases heq; exact ⟨b, rfl, hinc⟩
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at haft1; rw [← haft1] at heq; cases heq; cases hinc
  obtain ⟨s1, hap, h⟩ := result_bind_eq_ok h
  have hr1 : ResCapInv s1 := (apply6_resCapInv hr (by simp [nd.NO_ACTIONS]) (Or.inl fun en heq hinc => by
    obtain ⟨b, hb, hbinc⟩ := hred en heq hinc
    exact entry_some_pending (hb ▸ hbef) hbinc) hap).1
  obtain ⟨n1, hsd, h⟩ := result_bind_eq_ok h
  rw [ok.injEq] at h; subst h
  exact resCapInv_frame hr1 rfl (set_dest_cache hsd) (le_refl _)

private theorem discovery_preserves_resCapInv {s s' : ArrayLink} {now : U64}
    {src : Std.Array U8 6#usize} {p : Slice U8} {b : Bool}
    (hr : ResCapInv s) (h : discovery.Link.discovery Mem s now src p = ok (b, s')) :
    ResCapInv s' := by
  unfold discovery.Link.discovery at h
  obtain ⟨o, -, h⟩ := result_bind_eq_ok h
  cases o with
  | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr
  | some env =>
    dsimp only at h
    obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
    have hr1 : ResCapInv s1 := by
      split_ifs at hs1
      · exact timers_preserves_resCapInv hr hs1
      · rw [ok.injEq] at hs1; subst hs1; exact hr
    obtain ⟨bl, -, h⟩ := result_bind_eq_ok h
    obtain ⟨bm, -, h⟩ := result_bind_eq_ok h
    by_cases hskip : ((decide ¬bl = true || decide (env.source = 1#u128)) || bm) = true
    · rw [ite_eq_left hskip, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1
    · rw [ite_eq_right hskip] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨o1, -, h⟩ := result_bind_eq_ok h
      cases o1 with
      | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1
      | some rd =>
        dsimp only at h
        obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
        have hr2 : ResCapInv s2 := by
          split_ifs at hs2
          · have he := expire_anycast_owed_fields hs2
            exact resCapInv_frame hr1 he.1 (congrArg nd.Nd.cache he.2.1) (by rw [he.2.2])
          · rw [ok.injEq] at hs2; subst hs2; exact hr1
        cases hhdr : rd.header with
        | RouterSolicitation => rw [hhdr, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr2
        | RouterAdvertisement _ _ _ _ _ _ =>
          rw [hhdr] at h; dsimp only at h
          obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact router_advertised_preserves_resCapInv hr2 hs3
        | NeighborSolicitation tgt =>
          rw [hhdr] at h; dsimp only at h
          obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact solicited_preserves_resCapInv hr2 hs3
        | NeighborAdvertisement r sol ov tgt =>
          rw [hhdr] at h; dsimp only at h
          obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact advertised_preserves_resCapInv hr2 hs3
        | Redirect tgt dst =>
          rw [hhdr] at h; dsimp only at h
          obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact redirected_preserves_resCapInv hr2 hs3

private theorem learn_preserves_resCapInv {s s' : ArrayLink} {addr : U32}
    {link : Std.Array U8 6#usize} {now : U64} {ins : Insert} {b : Bool}
    (hr : ResCapInv s) (h : Link.learn Mem s addr link now ins = ok (b, s')) :
    ResCapInv s' := by
  unfold Link.learn at h
  obtain ⟨b0, -, h⟩ := result_bind_eq_ok h
  cases b0 with
  | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨u_til, -, h⟩ := result_bind_eq_ok h
    obtain ⟨cnt, -, h⟩ := result_bind_eq_ok h
    obtain ⟨pl, -, h⟩ := result_bind_eq_ok h
    obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
    cases b1 with
    | true =>
      simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨⟨n, back⟩, him, h⟩ := result_bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, hread, hback⟩ := slice_index_mut_ok_bounds s.neighbours pl n back him
      obtain ⟨i, -, h⟩ := result_bind_eq_ok h
      have hcap1 : ∀ (nb' : Neighbour), nb'.kept = n.kept →
          ResCapInv { s with neighbours := arrayMutBack s.neighbours (back nb') } := by
        intro nb' hkp
        refine ⟨hr.1.replace_arp hread (hback nb') rfl ?_, hr.2⟩
        have hpeq : isPendingArp nb' = isPendingArp n := by unfold isPendingArp; rw [hkp]
        rw [hpeq]
      by_cases hgt : now > i
      · rw [ite_eq_left hgt] at h
        obtain ⟨s1, hu, h⟩ := result_bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        have huf := unheld_fields hu
        exact resCapInv_frame (hcap1 { n with link := link, «until» := u_til } rfl)
          huf.1 (congrArg nd.Nd.cache huf.2.1) (by rw [huf.2.2])
      · rw [ite_eq_right hgt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        exact hcap1 { n with link := link, «until» := u_til } rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b2, -, h⟩ := result_bind_eq_ok h
      cases b2 with
      | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨at1, -, h⟩ := result_bind_eq_ok h
        by_cases hfull : at1 = cnt
        · rw [ite_eq_left hfull] at h
          obtain ⟨s1, hu, h⟩ := result_bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          have huf := unheld_fields hu
          exact resCapInv_frame hr huf.1 (congrArg nd.Nd.cache huf.2.1) (by rw [huf.2.2])
        · rw [ite_eq_right hfull] at h
          simp only [mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨⟨n, back⟩, him, h⟩ := result_bind_eq_ok h
          simp only [uncurry_apply_pair] at h
          obtain ⟨_, hread, hback⟩ := slice_index_mut_ok_bounds s.neighbours at1 n back him
          obtain ⟨i, -, h⟩ := result_bind_eq_ok h
          have hcap1 : ∀ (nb' : Neighbour), nb'.kept = .Resolved →
              ResCapInv { s with neighbours := arrayMutBack s.neighbours (back nb') } :=
            fun nb' hkp => ⟨hr.1.replace_arp hread (hback nb') rfl (by simp [isPendingArp, hkp]), hr.2⟩
          by_cases hgt : now > i
          · rw [ite_eq_left hgt] at h
            obtain ⟨s1, hu, h⟩ := result_bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            have huf := unheld_fields hu
            exact resCapInv_frame (hcap1 _ rfl) (by simpa using huf.1) (by simpa using congrArg nd.Nd.cache huf.2.1) (by rw [huf.2.2])
          · rw [ite_eq_right hgt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hcap1 _ rfl

private theorem arp_preserves_resCapInv {s s' : ArrayLink} {now : U64} {p : Slice U8}
    (hr : ResCapInv s) (h : Link.arp Mem s now p = ok s') :
    ResCapInv s' := by
  unfold Link.arp at h
  obtain ⟨r, -, h⟩ := result_bind_eq_ok h
  cases r with
  | Err _ => rw [ok.injEq] at h; subst h; exact hr
  | Ok dec =>
    dsimp only at h
    obtain ⟨i0, -, h⟩ := result_bind_eq_ok h
    obtain ⟨i1, -, h⟩ := result_bind_eq_ok h
    by_cases hbad : (((i0 != 1#u16 || i1 != IPV4) || dec.header.hardware_len != 6#u8) || dec.header.protocol_len != 4#u8) = true
    · rw [ite_eq_left hbad, ok.injEq] at h; subst h; exact hr
    · rw [ite_eq_right hbad] at h
      split_ifs at h
      · rw [ok.injEq] at h; subst h; exact hr
      · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        split_ifs at h
        · rw [ok.injEq] at h; subst h; exact hr
        · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact hr
          · obtain ⟨⟨merged, s1⟩, hl1, h⟩ := result_bind_eq_ok h
            have hr1 := learn_preserves_resCapInv hr hl1
            simp only [uncurry_apply_pair] at h
            obtain ⟨b_ours, -, h⟩ := result_bind_eq_ok h
            cases b_ours with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact hr1
            | true =>
              simp only [↓reduceIte] at h
              obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
              have hr2 : ResCapInv s2 := by
                cases merged with
                | true => simp only [↓reduceIte, ok.injEq] at hs2; subst hs2; exact hr1
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs2
                  obtain ⟨⟨_, s3⟩, hl3, hs2⟩ := result_bind_eq_ok hs2
                  simp only [uncurry_apply_pair, ok.injEq] at hs2; subst hs2; exact learn_preserves_resCapInv hr1 hl3
              obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              split_ifs at h
              · obtain ⟨⟨_, s3⟩, how, h⟩ := result_bind_eq_ok h
                simp only [uncurry_apply_pair, ok.injEq] at h; subst h
                have ho := owe_fields how
                exact resCapInv_frame hr2 ho.1 (congrArg nd.Nd.cache ho.2.1) (by rw [ho.2.2])
              · rw [ok.injEq] at h; subst h; exact hr2

private theorem arp_frame_preserves_resCapInv {s s' : ArrayLink} {p : Slice U8}
    (hr : ResCapInv s) (h : Link.arp_frame Mem s p = ok s') :
    ResCapInv s' := by
  unfold Link.arp_frame at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hr1 : ResCapInv s1 := by
    by_cases hfull : s.owed_len = sl.len
    · rw [ite_eq_left hfull] at hs1
      obtain ⟨s_t, hs_t, hs1⟩ := result_bind_eq_ok hs1
      have hrt : ResCapInv s_t := by
        split_ifs at hs_t
        · exact timers_preserves_resCapInv hr hs_t
        · rw [ok.injEq] at hs_t; subst hs_t; exact hr
      split_ifs at hs1
      · exact prune_owed_preserves_resCapInv hrt hs1
      · rw [ok.injEq] at hs1; subst hs1; exact hrt
    · rw [ite_eq_right hfull, ok.injEq] at hs1; subst hs1; exact hr
  obtain ⟨⟨b, s2⟩, hrec, h⟩ := result_bind_eq_ok h
  have hr2_f := reclaim_unready_owed_fields hrec
  have hr2 : ResCapInv s2 := resCapInv_frame hr1 hr2_f.1 (congrArg nd.Nd.cache hr2_f.2.1) (by rw [hr2_f.2.2])
  simp only [uncurry_apply_pair] at h
  cases b with
  | true => simp only [↓reduceIte] at h; exact arp_preserves_resCapInv hr2 h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact hr2

/-! ## Section 5: Exported Preservation Theorems (`resolve4`, `resolve6`, `wrap`, `emit`, `unsent`, `arrive`) -/

/-- IPv4 `resolve4` preserves `ResolutionCapacity`. -/
theorem resolve4_preserves_resolution_capacity {s s' : ArrayLink} {now : U64} {addr : U32}
    (cap : ResolutionCapacity s) (h : Link.resolve4 Mem s now addr = ok s') :
    ResolutionCapacity s' := by
  have hwidth : s.owed_up_len.val ≤ 32 := by unfold ResolutionCapacity at cap; omega
  have hslot : ∀ (idx : Usize) (isMiss : Bool) (hstep : (do
      let sl ← Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let before ← Slice.index_usize sl idx
      let unresolved ←
        if isMiss = true then ok false
        else match before.kept with | .Empty => ok false | .Unresolved => ok true | .Resolved => ok false
      if unresolved = true then
        let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
        let (n, index_mut_back) ← Slice.index_mut_usize s1 idx
        let n1 ← if isMiss = true then ok { NO_NEIGHBOUR with address := addr }
                 else if unresolved = true then ok n else ok { n with sent := 0#u8 }
        let s2 := index_mut_back { n1 with kept := .Unresolved, want := .Yes }
        let t := as_mut_back s2
        let ready ← Link.ready_at Mem { s with neighbours := t } idx
        Link.ask_at Mem { s with neighbours := t } ready
      else
        let b2 ← Link.has_resolution_credit Mem s false
        if b2 = true then
          let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
          let (n, index_mut_back) ← Slice.index_mut_usize s1 idx
          let n1 ← if isMiss = true then ok { NO_NEIGHBOUR with address := addr }
                   else if unresolved = true then ok n else ok { n with sent := 0#u8 }
          let s2 := index_mut_back { n1 with kept := .Unresolved, want := .Yes }
          let t := as_mut_back s2
          let ready ← Link.ready_at Mem { s with neighbours := t } idx
          Link.ask_at Mem { s with neighbours := t } ready
        else ok s) = ok s'), ResolutionCapacity s' := by
    intro idx isMiss h1
    simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok] at h1
    obtain ⟨before, hbef, h1⟩ := result_bind_eq_ok h1
    obtain ⟨hidx8, hread_b⟩ := slice_index_ok_bounds s.neighbours idx before hbef
    obtain ⟨unres, hunres, h1⟩ := result_bind_eq_ok h1
    cases unres with
    | true =>
      have hbk : before.kept = .Unresolved := by
        cases isMiss with
        | true => simp at hunres
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hunres
          cases hkp : before.kept <;> simp [hkp] at hunres; rfl
      simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h1
      obtain ⟨⟨n, back⟩, him, h1⟩ := result_bind_eq_ok h1
      obtain ⟨_, _, hback⟩ := slice_index_mut_ok_bounds s.neighbours idx n back him
      obtain ⟨n1, -, h1⟩ := result_bind_eq_ok h1
      obtain ⟨_, -, h1⟩ := result_bind_eq_ok h1
      have ha := ask_at_fields h1
      have hcap1 : ResolutionCapacity { s with neighbours := arrayMutBack s.neighbours (back { n1 with kept := .Unresolved, want := .Yes }) } :=
        cap.replace_arp hread_b (hback _) rfl (by simp [isPendingArp, hbk])
      exact hcap1.frame ha.1 (congrArg nd.Nd.cache ha.2.1) (by rw [ha.2.2])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨bcr, hbcr, h1⟩ := result_bind_eq_ok h1
      cases bcr with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1; subst h1; exact cap
      | true =>
        simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h1
        obtain ⟨⟨n, back⟩, him, h1⟩ := result_bind_eq_ok h1
        obtain ⟨_, _, hback⟩ := slice_index_mut_ok_bounds s.neighbours idx n back him
        obtain ⟨n1, -, h1⟩ := result_bind_eq_ok h1
        obtain ⟨_, -, h1⟩ := result_bind_eq_ok h1
        have ha := ask_at_fields h1
        apply ResolutionCapacity.admitted hwidth hbcr ha.2.2
        unfold pendingArpCount pendingNdCount
        rw [ha.1, congrArg nd.Nd.cache ha.2.1]
        change (arrayMutBack s.neighbours (back { n1 with kept := .Unresolved, want := .Yes })).val.countP isPendingArp +
          s.nd.cache.val.countP isPendingNd ≤ s.neighbours.val.countP isPendingArp + s.nd.cache.val.countP isPendingNd + 1
        rw [hback]
        have := countP_set_le_add_one isPendingArp s.neighbours.val idx.val { n1 with kept := .Unresolved, want := .Yes } hidx8
        omega
  unfold Link.resolve4 at h
  obtain ⟨b0, -, h⟩ := result_bind_eq_ok h
  cases b0 with
  | true => simp only [↓reduceIte, ok.injEq] at h; subst h; exact cap
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
    cases b1 with
    | true => simp only [↓reduceIte, ok.injEq] at h; subst h; exact cap
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h
      · obtain ⟨b2, -, h⟩ := result_bind_eq_ok h
        cases b2 with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          have ha := ask_at_fields h; exact cap.frame ha.1 (congrArg nd.Nd.cache ha.2.1) (by rw [ha.2.2])
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact cap
      · obtain ⟨cnt, -, h⟩ := result_bind_eq_ok h
        obtain ⟨pl, -, h⟩ := result_bind_eq_ok h
        by_cases hmiss : pl = cnt
        · rw [ite_eq_left hmiss] at h
          obtain ⟨at1, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            have ha := ask_at_fields h; exact cap.frame ha.1 (congrArg nd.Nd.cache ha.2.1) (by rw [ha.2.2])
          · exact hslot at1 true (by simpa [hmiss] using h)
        · rw [ite_eq_right hmiss] at h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact cap
          · simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok] at h
            obtain ⟨before, hbef, h⟩ := result_bind_eq_ok h
            obtain ⟨hpl8, hread_b⟩ := slice_index_ok_bounds s.neighbours pl before hbef
            obtain ⟨unres, hunres, h⟩ := result_bind_eq_ok h
            cases unres with
            | true =>
              have hbk : before.kept = .Unresolved := by
                cases hkp : before.kept <;> simp [hkp] at hunres; rfl
              simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
              obtain ⟨⟨n, back⟩, him, h⟩ := result_bind_eq_ok h
              simp only [uncurry_apply_pair] at h
              obtain ⟨_, _, hback⟩ := slice_index_mut_ok_bounds s.neighbours pl n back him
              obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              have ha := ask_at_fields h
              have hcap1 : ResolutionCapacity { s with neighbours := arrayMutBack s.neighbours (back { n with kept := .Unresolved, want := .Yes }) } :=
                cap.replace_arp hread_b (hback _) rfl (by simp [isPendingArp, hbk])
              exact hcap1.frame ha.1 (congrArg nd.Nd.cache ha.2.1) (by rw [ha.2.2])
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨bcr, hbcr, h⟩ := result_bind_eq_ok h
              cases bcr with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; exact cap
              | true =>
                simp only [↓reduceIte, mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
                obtain ⟨⟨n, back⟩, him, h⟩ := result_bind_eq_ok h
                simp only [uncurry_apply_pair] at h
                obtain ⟨_, _, hback⟩ := slice_index_mut_ok_bounds s.neighbours pl n back him
                obtain ⟨_, -, h⟩ := result_bind_eq_ok h
                have ha := ask_at_fields h
                apply ResolutionCapacity.admitted hwidth hbcr ha.2.2
                unfold pendingArpCount pendingNdCount
                rw [ha.1, congrArg nd.Nd.cache ha.2.1]
                change (arrayMutBack s.neighbours (back { n with kept := .Unresolved, sent := 0#u8, want := .Yes })).val.countP isPendingArp +
                  s.nd.cache.val.countP isPendingNd ≤ s.neighbours.val.countP isPendingArp + s.nd.cache.val.countP isPendingNd + 1
                rw [hback]
                have := countP_set_le_add_one isPendingArp s.neighbours.val pl.val { n with kept := .Unresolved, sent := 0#u8, want := .Yes } hpl8
                omega

/-- IPv6 `resolve6` preserves `ResolutionCapacity`. -/
theorem resolve6_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} {now : U64} {addr : U128}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : discovery.Link.resolve6 Mem s now addr = ok s') :
    ResolutionCapacity s' :=
  (resolve6_preserves_resCapInv ⟨cap, inv.cache_nodup⟩ h).1

/-- `Link.wrap` (IPv4 & IPv6) preserves `ResolutionCapacity`. -/
theorem wrap_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} {now : U64}
    {rq : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s', out')) :
    ResolutionCapacity s' := by
  have hr : ResCapInv s := ⟨cap, inv.cache_nodup⟩
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  obtain ⟨⟨m, b⟩, hmb, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split_ifs at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap.frame rfl rfl (le_refl _)
  · obtain ⟨od, -, h⟩ := result_bind_eq_ok h
    cases od with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap.frame rfl rfl (le_refl _)
    | some _ =>
      dsimp only at h
      unfold Link.wrap_resolved at h
      rw [call_time_eq, Std.bind_ok] at h
      obtain ⟨⟨m1, b1⟩, -, h⟩ := result_bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      split_ifs at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap.frame rfl rfl (le_refl _)
      · obtain ⟨⟨s1, _⟩, hs1, h⟩ := result_bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
        cases hhop : rq.next_hop with
        | V4 _ =>
          simp only [hhop, ok.injEq, Prod.mk.injEq] at hs1; rw [← hs1.1]; exact cap.frame rfl rfl (le_refl _)
        | V6 a =>
          simp only [hhop] at hs1
          obtain ⟨hop, -, hs1⟩ := result_bind_eq_ok hs1
          obtain ⟨s2, hw6, hs1⟩ := result_bind_eq_ok hs1
          rw [ok.injEq, Prod.mk.injEq] at hs1; rw [← hs1.1]
          unfold Link.wrapping6 at hw6
          rw [advance_spec, callNow_callNow, Std.bind_ok] at hw6
          generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at hw6
          obtain ⟨dst, -, hw6⟩ := result_bind_eq_ok hw6
          unfold discovery.Link.sending6 at hw6
          obtain ⟨_, -, hw6⟩ := result_bind_eq_ok hw6
          obtain ⟨_, -, hw6⟩ := result_bind_eq_ok hw6
          obtain ⟨sa, hsa, hw6⟩ := result_bind_eq_ok hw6
          have hra : ResCapInv sa := by
            split_ifs at hsa
            · obtain ⟨n1, hsd, hsa⟩ := result_bind_eq_ok hsa
              rw [ok.injEq] at hsa; subst hsa
              exact resCapInv_frame hr rfl (set_dest_cache hsd) (le_refl _)
            · rw [ok.injEq] at hsa; subst hsa; exact resCapInv_frame hr rfl rfl (le_refl _)
          obtain ⟨pl, hpl, hw6⟩ := result_bind_eq_ok hw6
          rw [cache_len_ok, Std.bind_ok] at hw6
          split_ifs at hw6
          · rw [ok.injEq] at hw6; subst hw6; exact hra.1
          · simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at hw6
            obtain ⟨n, hn, hw6⟩ := result_bind_eq_ok hw6
            obtain ⟨hpl8, hread_n⟩ := slice_index_ok_bounds sa.nd.cache pl n hn
            rw [cache_len_8] at hpl8
            obtain ⟨⟨r0, b2⟩, hr0, hw6⟩ := result_bind_eq_ok hw6
            simp only [uncurry_apply_pair] at hw6
            obtain ⟨⟨s0, b3⟩, -, hw6⟩ := result_bind_eq_ok hw6
            simp only [uncurry_apply_pair] at hw6
            obtain ⟨sb, hsb, hw6⟩ := result_bind_eq_ok hw6
            have hrb : ResCapInv sb := by
              by_cases hbt : (b2 && b3) = true
              · simp only [hbt, ↓reduceIte] at hsb
                have hr0_eq : r0 = n.entry.reach := by
                  cases hrc : n.entry.reach <;> rw [hrc, ok.injEq, Prod.mk.injEq] at hr0 <;> exact hr0.1.symm
                have hpl_nz : n.address ≠ 0#u128 := by
                  obtain ⟨pl', hpl', -, -, hpl_lt, -⟩ := place_spec sa.nd hop
                  rw [hpl, ok.injEq] at hpl'; subst hpl'
                  obtain ⟨hnz, nb', hread', haddr'⟩ := hpl_lt hpl8
                  rw [hread_n, Option.some.injEq] at hread'; subst hread'; exact haddr' ▸ hnz
                exact neighbour_timer_preserves_resCapInv
                  (n := { n with entry := { n.entry with reach := r0 }, want_ns := s0 })
                  hra hpl8 hread_n rfl hpl_nz rfl hr0_eq hsb
              · rw [ite_eq_right hbt, ok.injEq] at hsb; subst hsb; exact hra
            obtain ⟨n1, -, hw6⟩ := result_bind_eq_ok hw6
            obtain ⟨⟨r1, b4⟩, hr1, hw6⟩ := result_bind_eq_ok hw6
            simp only [uncurry_apply_pair] at hw6
            cases b4 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hw6; subst hw6; exact hrb.1
            | true =>
              simp only [↓reduceIte] at hw6
              have hr1_st : r1 = .Stale := by
                cases hrc : n1.entry.reach <;> rw [hrc, ok.injEq, Prod.mk.injEq] at hr1 <;>
                  (rcases hr1 with ⟨rfl, hb4⟩; first | rfl | cases hb4)
              subst hr1_st
              obtain ⟨⟨aft, act⟩, hnud, hw6⟩ := result_bind_eq_ok hw6
              simp only [uncurry_apply_pair] at hw6
              unfold nd.nud_step nd.in_state at hnud
              simp only [Std.bind_ok, ↓reduceIte, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hnud
              rcases hnud with ⟨rfl, rfl⟩
              exact (apply6_resCapInv hrb (by simp [nd.NO_ACTIONS])
                (Or.inl fun _ heq hinc => by cases heq; cases hinc) hw6).1.1

/-- `Link.emit` preserves `ResolutionCapacity`. -/
theorem emit_preserves_resolution_capacity {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out = ok (s', out')) :
    ResolutionCapacity s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  rw [advance_spec, Std.bind_ok] at h
  generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at h
  let s1 : ArrayLink := { s with now := now1 }
  have cap1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  change (do let ready ← discovery.Link.ready_owed_offset Mem s1; _) = ok (s', out') at h
  obtain ⟨rdy, -, h⟩ := result_bind_eq_ok h
  by_cases hrdy : rdy = s1.owed_len
  · rw [ite_eq_left hrdy] at h
    obtain ⟨⟨b, s2, out1⟩, hwnd, h⟩ := result_bind_eq_ok h
    have cap2 : ResolutionCapacity s2 := by
      unfold discovery.Link.write_nd_ready at hwnd
      obtain ⟨dad, -, hwnd⟩ := result_bind_eq_ok hwnd
      split_ifs at hwnd
      · obtain ⟨⟨s2', _⟩, hed, hwnd⟩ := result_bind_eq_ok hwnd
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]
        unfold discovery.Link.emit_dad at hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨⟨_, _⟩, -, hed⟩ := result_bind_eq_ok hed; simp only [uncurry_apply_pair] at hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨⟨_, _⟩, -, hed⟩ := result_bind_eq_ok hed; simp only [uncurry_apply_pair] at hed
        obtain ⟨⟨_, _⟩, -, hed⟩ := result_bind_eq_ok hed; simp only [uncurry_apply_pair] at hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        obtain ⟨_, -, hed⟩ := result_bind_eq_ok hed
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hed; rw [← hed.1]; exact cap1.frame rfl rfl (le_refl _)
      · obtain ⟨ns, -, hwnd⟩ := result_bind_eq_ok hwnd
        obtain ⟨_, -, hwnd⟩ := result_bind_eq_ok hwnd
        split_ifs at hwnd
        · obtain ⟨⟨s2', _⟩, hens, hwnd⟩ := result_bind_eq_ok hwnd
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]
          unfold discovery.Link.emit_ns at hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨⟨_, _, _⟩, -, hens⟩ := result_bind_eq_ok hens; simp only [uncurry_apply_pair] at hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨⟨_, _⟩, -, hens⟩ := result_bind_eq_ok hens; simp only [uncurry_apply_pair] at hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨⟨_, _⟩, -, hens⟩ := result_bind_eq_ok hens; simp only [uncurry_apply_pair] at hens
          simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hens
          obtain ⟨⟨entry, back⟩, him, hens⟩ := result_bind_eq_ok hens
          simp only [uncurry_apply_pair] at hens
          obtain ⟨_, hread, hback⟩ := slice_index_mut_ok_bounds s1.nd.cache ns entry back him
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          obtain ⟨_, -, hens⟩ := result_bind_eq_ok hens
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hens; rw [← hens.1]
          exact cap1.replace_nd hread rfl (hback _) (le_refl _)
        · obtain ⟨_, -, hwnd⟩ := result_bind_eq_ok hwnd
          split_ifs at hwnd
          · obtain ⟨⟨s2', _⟩, hers, hwnd⟩ := result_bind_eq_ok hwnd
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]
            unfold discovery.Link.emit_rs at hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨⟨_, _⟩, -, hers⟩ := result_bind_eq_ok hers; simp only [uncurry_apply_pair] at hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            obtain ⟨⟨_, _⟩, -, hers⟩ := result_bind_eq_ok hers; simp only [uncurry_apply_pair] at hers
            obtain ⟨_, -, hers⟩ := result_bind_eq_ok hers
            simp only [ok.injEq, Prod.mk.injEq] at hers; rw [← hers.1]; exact cap1.frame rfl rfl (le_refl _)
          · simp only [ok.injEq, Prod.mk.injEq] at hwnd; rw [← hwnd.2.1]; exact cap1
    simp only [uncurry_apply_pair] at h
    cases b with
    | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold Link.write_request at h
      obtain ⟨pl, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2
      · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        simp only [mem_nb_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
        obtain ⟨⟨n1, back⟩, him, h⟩ := result_bind_eq_ok h
        obtain ⟨_, hread, hback⟩ := slice_index_mut_ok_bounds s2.neighbours pl n1 back him
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
        exact cap2.replace_arp hread (hback _) rfl (le_refl _)
  · rw [ite_eq_right hrdy] at h
    obtain ⟨⟨ow, s2⟩, hpop, h⟩ := result_bind_eq_ok h
    have hp := pop_owed_fields hpop
    have cap2 : ResolutionCapacity s2 := cap1.frame hp.1 (congrArg nd.Nd.cache hp.2.1) (by rw [hp.2.2.1])
    cases ow with
    | Arp _ =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2
    | Nd _ =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact cap2

/-- `Link.unsent` preserves `ResolutionCapacity`. -/
theorem unsent_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} {now : U64}
    {f : fictionet_interface_datagrams.SendRefusal}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s now f = ok s') :
    ResolutionCapacity s' := by
  have hdrop : ∀ (x : ArrayLink) (qx : _root_.Link.Calls.State) (rdy : Usize),
      StateInv c x qx → ResolutionCapacity x →
      Link.drop_unsent Mem x x.now rdy = ok s' → ResolutionCapacity s' := by
    intro x qx rdy invx capx hd
    unfold Link.drop_unsent at hd
    by_cases hrdy : rdy = x.owed_len
    · rw [ite_eq_left hrdy] at hd
      obtain ⟨nd_len, -, hd⟩ := result_bind_eq_ok hd
      by_cases hpos : nd_len > 0#usize
      · rw [ite_eq_left hpos] at hd
        obtain ⟨s_sc, -, hd⟩ := result_bind_eq_ok hd
        by_cases hle : nd_len ≤ s_sc.len
        · simp only [hle, ↓reduceIte] at hd
          obtain ⟨⟨_, _⟩, -, hd⟩ := result_bind_eq_ok hd
          simp only [uncurry_apply_pair] at hd
          obtain ⟨⟨s2, _⟩, hem, hd⟩ := result_bind_eq_ok hd
          simp only [uncurry_apply_pair, ok.injEq] at hd; subst hd
          exact emit_preserves_resolution_capacity capx hem
        · simp only [hle, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx
      · rw [ite_eq_right hpos] at hd
        obtain ⟨⟨o_r, x1⟩, hreq, hd⟩ := result_bind_eq_ok hd
        have capx1 : ResolutionCapacity x1 :=
          request_header_preserves_resolution_capacity invx hreq capx
        simp only [uncurry_apply_pair] at hd
        by_cases hsome : core.option.Option.is_some o_r = true
        · simp only [hsome, ↓reduceIte] at hd
          obtain ⟨s_sc, -, hd⟩ := result_bind_eq_ok hd
          by_cases hle : MIN_FRAME ≤ s_sc.len
          · simp only [hle, ↓reduceIte] at hd
            obtain ⟨⟨_, _⟩, -, hd⟩ := result_bind_eq_ok hd
            simp only [uncurry_apply_pair] at hd
            obtain ⟨⟨s2, _⟩, hem, hd⟩ := result_bind_eq_ok hd
            simp only [uncurry_apply_pair, ok.injEq] at hd; subst hd
            exact emit_preserves_resolution_capacity capx1 hem
          · simp only [hle, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx1
        · simp only [hsome, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx1
    · rw [ite_eq_right hrdy] at hd
      obtain ⟨_, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨_, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨_, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨ow_len, -, hd⟩ := result_bind_eq_ok hd
      obtain ⟨s_sc, -, hd⟩ := result_bind_eq_ok hd
      by_cases hle : ow_len ≤ s_sc.len
      · simp only [hle, ↓reduceIte] at hd
        obtain ⟨⟨_, _⟩, -, hd⟩ := result_bind_eq_ok hd
        simp only [uncurry_apply_pair] at hd
        obtain ⟨⟨s2, _⟩, hem, hd⟩ := result_bind_eq_ok hd
        simp only [uncurry_apply_pair, ok.injEq] at hd; subst hd
        exact emit_preserves_resolution_capacity capx hem
      · simp only [hle, ↓reduceIte, ok.injEq] at hd; subst hd; exact capx
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at h
  rw [advance_spec, Std.bind_ok] at h
  generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at h
  let s1 : ArrayLink := { s with now := now1 }
  have hle : s.now.val ≤ now1.val := by
    rw [← hnow1]; split_ifs with hlt
    · exact Nat.le_of_lt hlt
    · exact le_refl _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
  have cap1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  change (do let ready ← discovery.Link.ready_owed_offset Mem s1; _) = ok s' at h
  obtain ⟨rdy, -, h⟩ := result_bind_eq_ok h
  by_cases hrdy : rdy = s1.owed_len
  · rw [ite_eq_left hrdy] at h
    obtain ⟨dad, -, h⟩ := result_bind_eq_ok h
    by_cases hdad : dad < s1.nd.own_len
    · rw [ite_eq_left hdad] at h
      unfold discovery.Link.dad_refused at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      simp only [uncurry_apply_pair, ok.injEq] at h; subst h; exact cap1.frame rfl rfl (le_refl _)
    · rw [ite_eq_right hdad] at h; exact hdrop s1 (q.at now1.val) rdy inv1 cap1 h
  · rw [ite_eq_right hrdy] at h; exact hdrop s1 (q.at now1.val) rdy inv1 cap1 h

/-- `Link.arrive` preserves `ResolutionCapacity`. -/
theorem arrive_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} {now : U64}
    {below : fictionet_interface_frames.Wire (Slice U8)} {a}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Mem s now below = ok (a, s')) :
    ResolutionCapacity s' := by
  have hr : ResCapInv s := ⟨cap, inv.cache_nodup⟩
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive at h
  rw [call_time_eq, Std.bind_ok] at h
  obtain ⟨⟨m, b⟩, -, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact cap.frame rfl rfl (le_refl _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [advance_spec, callNow_callNow, Std.bind_ok] at h
    generalize hnow1 : (if callNow now > s.now then callNow now else s.now) = now1 at h
    let s1 : ArrayLink := { s with medium := m, now := now1 }
    have hr1 : ResCapInv s1 := resCapInv_frame hr rfl rfl (le_refl _)
    obtain ⟨r, -, h⟩ := result_bind_eq_ok h
    cases r with
    | Err _ => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
    | Ok frame =>
      dsimp only at h
      split_ifs at h
      · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
      · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        obtain ⟨_, -, h⟩ := result_bind_eq_ok h
        split_ifs at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
        · cases hpl : frame.payload with
          | Llc _ => simp only [hpl, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
          | Typed kind _ =>
            simp only [hpl] at h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            unfold Link.client at h
            obtain ⟨b_own, -, h⟩ := result_bind_eq_ok h
            cases b_own with
            | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨o, -, h⟩ := result_bind_eq_ok h
              cases o with
              | none =>
                dsimp only at h
                by_cases harp : kind = ARP
                · rw [ite_eq_left harp] at h
                  obtain ⟨s2, ha, h⟩ := result_bind_eq_ok h
                  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
                  exact (arp_frame_preserves_resCapInv hr1 ha).1
                · rw [ite_eq_right harp, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1
              | some _ =>
                dsimp only at h
                by_cases hv6 : kind = IPV6
                · rw [ite_eq_left hv6] at h
                  obtain ⟨⟨_, s2⟩, hd, h⟩ := result_bind_eq_ok h
                  simp only [uncurry_apply_pair] at h
                  split_ifs at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact (discovery_preserves_resCapInv hr1 hd).1)
                · rw [ite_eq_right hv6, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hr1.1

#print axioms resolve4_preserves_resolution_capacity
#print axioms resolve6_preserves_resolution_capacity
#print axioms wrap_preserves_resolution_capacity
#print axioms emit_preserves_resolution_capacity
#print axioms unsent_preserves_resolution_capacity
#print axioms arrive_preserves_resolution_capacity

end LinkLayerResCap
