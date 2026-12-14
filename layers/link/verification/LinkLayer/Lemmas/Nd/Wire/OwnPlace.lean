import LinkLayer.Effect.Header
import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Wire.EmitDad
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.StationSend

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

This file: `nd_has_tentative_loop_spec`, `nd_has_tentative_spec`, `nd_has_tentative_iff_own`, `NdPlaceLoopSpecPost`, `nd_place_loop_spec`, `NdPlaceSpecPost`, and more. -/
open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdWire

/-! ## Part 4: IPv6 `header` and `wrap` -/

/-! ### `nd.Nd` lookup and count helpers -/

theorem nd_has_tentative_loop_spec (owned : Slice nd.Own) (k : Usize)
    (hk : k.val ≤ owned.val.length) :
    ∃ b, nd.Nd.has_tentative_loop owned k = ok b ∧
      (b = true ↔ ∃ i, k.val ≤ i ∧ i < owned.val.length ∧
        ∃ o, owned.val[i]? = some o ∧ o.state = .Tentative) := by
  suffices ∀ (n : Nat) (k : Usize), k.val ≤ owned.val.length → owned.val.length - k.val = n →
      ∃ b, nd.Nd.has_tentative_loop owned k = ok b ∧
        (b = true ↔ ∃ i, k.val ≤ i ∧ i < owned.val.length ∧
          ∃ o, owned.val[i]? = some o ∧ o.state = .Tentative) from
    this (owned.val.length - k.val) k hk rfl
  intro n
  induction n with
  | zero =>
    intro k hk hdiff
    have hkeq : k.val = owned.val.length := by omega
    have hlt : ¬ (k < Slice.len owned) := by
      intro h; have : k.val < (Slice.len owned).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    refine ⟨false, ?_, ?_⟩
    · unfold nd.Nd.has_tentative_loop; simp only [hlt, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff]; rintro ⟨i, hi1, hi2, -⟩; omega
  | succ m ih =>
    intro k hk hdiff
    have hklt : k.val < owned.val.length := by omega
    have hlt : k < Slice.len owned := by
      have hlen_eq : (Slice.len owned).val = owned.val.length := by simp
      scalar_tac
    obtain ⟨o, ho, ho_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned k (by simp [Slice.length]; exact hklt))
    have ho_get : owned.val[k.val]? = some o := by
      rw [List.getElem?_eq_getElem hklt, ho_eq]
    cases hst : o.state with
    | Tentative =>
      refine ⟨true, ?_, ?_⟩
      · unfold nd.Nd.has_tentative_loop
        simp only [hlt, ↓reduceIte, ho, Std.bind_ok, hst]
      · simp only [true_iff]
        exact ⟨k.val, le_refl _, hklt, o, ho_get, hst⟩
    | Assigned | Duplicate =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by
          have : owned.val.length ≤ Usize.max := owned.property
          scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      obtain ⟨b, hrec, hb_iff⟩ := ih k1 (by omega) (by omega)
      refine ⟨b, ?_, ?_⟩
      · unfold nd.Nd.has_tentative_loop
        simp only [hlt, ↓reduceIte, ho, Std.bind_ok, hst, Bool.false_eq_true, hk1]
        exact hrec
      · rw [hb_iff]
        constructor
        · rintro ⟨i, hi1, hi2, o', ho', hst'⟩
          exact ⟨i, by omega, hi2, o', ho', hst'⟩
        · rintro ⟨i, hi1, hi2, o', ho', hst'⟩
          by_cases hik : i = k.val
          · subst hik; rw [ho_get] at ho'; cases ho'; rw [hst] at hst'; cases hst'
          · exact ⟨i, by omega, hi2, o', ho', hst'⟩

section NdState

variable (ndState : nd.Nd memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize) (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize) (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize))

theorem nd_has_tentative_spec (hlen : ndState.own_len.val ≤ 4) :
    ∃ b, nd.Nd.has_tentative Mem ndState = ok b ∧
      (b = true ↔ ∃ i < ndState.own_len.val, ∃ o, ndState.own.val[i]? = some o ∧ o.state = .Tentative) := by
  unfold nd.Nd.has_tentative
  obtain ⟨owned, hown, hownv, hownl⟩ := nd_owned_spec ndState hlen
  rw [hown, Std.bind_ok]
  obtain ⟨b, hloop, hb_iff⟩ := nd_has_tentative_loop_spec owned 0#usize (by simp)
  refine ⟨b, hloop, ?_⟩
  rw [hb_iff]
  constructor
  · rintro ⟨i, -, hi, o, ho, hst⟩
    rw [hownl] at hi
    rw [hownv, List.getElem?_take_of_lt hi] at ho
    exact ⟨i, hi, o, ho, hst⟩
  · rintro ⟨i, hi, o, ho, hst⟩
    exact ⟨i, by simp, by omega, o, by rw [hownv, List.getElem?_take_of_lt hi]; exact ho, hst⟩

theorem nd_has_tentative_iff_own {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {b : Bool} (h : nd.Nd.has_tentative Mem s.nd = ok b) :
    b = true ↔ ∃ o ∈ q.nd.own, ∃ d, o.status = .tentative d := by
  obtain ⟨b', hb', hb_iff⟩ := nd_has_tentative_spec s.nd inv.own_len_le
  rw [h, ok.injEq] at hb'; subst hb'
  rw [hb_iff, inv.own_eq]
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hlen := inv.own_len_le
  constructor
  · rintro ⟨i, hi, o, ho, hst⟩
    have hmem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
      have h1 : (s.nd.own.val.take s.nd.own_len.val)[i]? = some o := by
        rw [List.getElem?_take_of_lt hi]; exact ho
      have hlen_t : i < (s.nd.own.val.take s.nd.own_len.val).length := by
        rw [List.length_take, hown4]; omega
      have h2 := List.getElem?_eq_getElem hlen_t
      rw [h1] at h2; rw [Option.some.inj h2]; exact List.getElem_mem hlen_t
    refine ⟨⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩, ?_,
      ⟨o.dad.sent.val, 0⟩, rfl⟩
    rw [List.mem_filterMap]
    exact ⟨o, hmem, by simp [hst]⟩
  · rintro ⟨o, ho, d, hd⟩
    rw [List.mem_filterMap] at ho
    obtain ⟨x, hx, hfx⟩ := ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_lt : i < s.nd.own_len.val := by
      rw [List.length_take, hown4] at hi; omega
    have hx_get : s.nd.own.val[i]? = some ((s.nd.own.val.take s.nd.own_len.val)[i]'hi) := by
      rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    cases hxs : ((s.nd.own.val.take s.nd.own_len.val)[i]'hi).state with
    | Tentative => exact ⟨i, hi_lt, _, hx_get, hxs⟩
    | Assigned =>
      rw [hxs] at hfx
      cases hfx; cases hd
    | Duplicate =>
      rw [hxs] at hfx
      cases hfx

/-- What `nd_place_loop_spec` gives about `idx`. -/
structure NdPlaceLoopSpecPost (addr : U128) (cache : Slice nd.Neighbour6) (k : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.place_loop addr cache k = ok idx
  k_le : k.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ n, cache.val[idx.val]? = some n ∧ n.address = addr)
  none_between : (∀ j, k.val ≤ j → j < idx.val → ∀ n, cache.val[j]? = some n → n.address ≠ addr)

theorem nd_place_loop_spec (addr : U128) (cache : Slice nd.Neighbour6) (k : Usize)
    (hlen : cache.val.length = 8) (hk : k.val ≤ 8) :
    ∃ idx, NdPlaceLoopSpecPost addr cache k idx := by
  suffices ∀ (m : Nat) (k : Usize), k.val ≤ 8 → 8 - k.val = m →
      ∃ idx, NdPlaceLoopSpecPost addr cache k idx from
    this (8 - k.val) k hk rfl
  intro m
  induction m with
  | zero =>
    intro k hk hdiff
    have hkeq : k.val = 8 := by omega
    have hlt : ¬ (k < Slice.len cache) := by
      intro h; have : k.val < (Slice.len cache).val := by scalar_tac
      simp only [Slice.len_val, Slice.length, hlen] at this; omega
    have hlen8 : (Slice.len cache).val = 8 := by simp [hlen]
    refine ⟨Slice.len cache, { run := ?_, k_le := by omega, idx_le := by omega,
                               found := fun h => by omega, none_between := fun j hj1 hj2 => by omega }⟩
    unfold nd.Nd.place_loop; simp only [hlt, ↓reduceIte]
  | succ m ih =>
    intro k hk hdiff
    have hklt : k.val < 8 := by omega
    have hlt : k < Slice.len cache := by
      have hlen8 : (Slice.len cache).val = 8 := by simp [hlen]
      scalar_tac
    obtain ⟨n, hn, hn_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache k (by simp [Slice.length, hlen]; exact hklt))
    have hn_get : cache.val[k.val]? = some n := by
      rw [List.getElem?_eq_getElem (by omega), hn_eq]
    by_cases heq : n.address = addr
    · refine ⟨k, { run := ?_, k_le := le_refl _, idx_le := by omega,
                   found := fun _ => ⟨n, hn_get, heq⟩, none_between := fun j hj1 hj2 => by omega }⟩
      unfold nd.Nd.place_loop; simp only [hlt, ↓reduceIte, hn, Std.bind_ok, heq]
    · obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      obtain ⟨idx, post⟩ := ih k1 (by omega) (by omega)
      have hki := post.k_le
      have hprev := post.none_between
      refine ⟨idx, { run := ?_, k_le := by omega, idx_le := post.idx_le, found := post.found,
                     none_between := fun j hj1 hj2 n' hn' => ?_ }⟩
      · unfold nd.Nd.place_loop
        simp only [hlt, ↓reduceIte, hn, Std.bind_ok, heq, hk1]
        exact post.run
      · by_cases hjk : j = k.val
        · subst hjk; rw [hn_get] at hn'; cases hn'; exact heq
        · exact hprev j (by omega) hj2 n' hn'

/-- What `nd_place_spec` gives about `idx`. -/
structure NdPlaceSpecPost (ndState : ArrayNd) (addr : U128) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.place Mem ndState addr = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → addr ≠ 0#u128 ∧ ∃ n, ndState.cache.val[idx.val]? = some n ∧ n.address = addr)
  absent : (idx.val = 8 → addr = 0#u128 ∨
      ∀ j < 8, ∀ n, ndState.cache.val[j]? = some n → n.address ≠ addr)

theorem nd_place_spec (addr : U128) :
    ∃ idx, NdPlaceSpecPost ndState addr idx := by
  have hlen8 : (Slice.len ndState.cache.to_slice).val = 8 := by
    simp [Array.val_to_slice, ndState.cache.property]
  by_cases h0 : addr = 0#u128
  · refine ⟨Slice.len ndState.cache.to_slice, { run := ?_, idx_le := by omega,
                                                found := fun h => by omega, absent := fun _ => Or.inl h0 }⟩
    unfold nd.Nd.place
    simp only [array_as_ref_eq, Std.bind_ok, h0, ↓reduceIte]
  · obtain ⟨idx, loop_post⟩ := nd_place_loop_spec addr ndState.cache.to_slice 0#usize
      (by simp [Array.val_to_slice, ndState.cache.property]) (by decide)
    have hloop := loop_post.run
    have hfound := loop_post.found
    have hprev := loop_post.none_between
    refine ⟨idx, { run := ?_, idx_le := loop_post.idx_le, found := ?_, absent := ?_ }⟩
    · unfold nd.Nd.place
      simp only [array_as_ref_eq, Std.bind_ok, h0, ↓reduceIte]
      exact hloop
    · intro hlt
      obtain ⟨n, hn, hna⟩ := hfound hlt
      exact ⟨h0, n, by simpa [Array.val_to_slice] using hn, hna⟩
    · intro heq; right; intro j hj n hn
      exact hprev j (by simp) (by omega) n (by simpa [Array.val_to_slice] using hn)

/-- What `resolution_failed6_read` gives about `place`, `failed`. -/
structure ResolutionFailed6ReadPost (s : ArrayLink) (a : Std.Array U8 16#usize) (place : Aeneas.Std.Usize) (failed : Bool) : Prop where
  place_run : nd.Nd.place Mem s.nd (core.num.U128.from_be_bytes a) = ok place
  run : Link.resolution_failed Mem s (.V6 a) = ok failed
  check : (failed = true ↔ ∃ n, s.nd.cache.val[place.val]? = some n ∧
      n.failed = true ∧ s.now.val < n.deadline.val)

/-- IPv6 resolution cooldown reads the selected native neighbor and its
deadline. An absent slot cannot report a cooldown. -/
theorem resolution_failed6_read (s : ArrayLink) (a : Std.Array U8 16#usize) :
    ∃ place failed, ResolutionFailed6ReadPost s a place failed := by
  obtain ⟨place, place_post⟩ := nd_place_spec s.nd (core.num.U128.from_be_bytes a)
  have readPlace := place_post.run
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice nd.Neighbour6)
      s.nd.cache.to_slice place = ok s.nd.cache.val[place.val]? := by
    change ok s.nd.cache.to_slice.val[place.val]? = _
    rw [Array.val_to_slice]
  have run : Link.resolution_failed Mem s (.V6 a) =
      core.option.Option.is_some_and
        (Link.resolution_failed.closure.Insts.CoreOpsFunctionFnOnceTupleShared0Neighbour6Bool Mem)
        s.nd.cache.val[place.val]? s := by
    unfold Link.resolution_failed
    simp only [array_as_ref_eq, lift, Std.bind_ok, readPlace, get]
  cases readRow : s.nd.cache.val[place.val]? with
  | none =>
    exact ⟨place, false, { place_run := readPlace,
                           run := by simp [run, readRow, core.option.Option.is_some_and]
                           check := by simp [readRow] }⟩
  | some row =>
    refine ⟨place, row.failed && decide (s.now.val < row.deadline.val),
      { place_run := readPlace, run := ?_, check := ?_ }⟩
    · have compare : (s.now < row.deadline) ↔ s.now.val < row.deadline.val := by
        constructor <;> intro h <;> scalar_tac
      rw [run, readRow]
      simp only [core.option.Option.is_some_and_some,
        Link.resolution_failed.closure.Insts.CoreOpsFunctionFnOnceTupleShared0Neighbour6Bool,
        Link.resolution_failed.closure.Insts.CoreOpsFunctionFnOnceTupleShared0Neighbour6Bool.call_once]
      cases row.failed <;> simp [compare]
    · simp [readRow]

/-- Over a uniquely keyed cache, the current IPv6 cooldown is exactly the
live failed row for that hop. -/
theorem resolution_failed6_lookup {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (a : Std.Array U8 16#usize)
    (nonzero : core.num.U128.from_be_bytes a ≠ 0#u128) :
    ∃ failed, Link.resolution_failed Mem s (.V6 a) = ok failed ∧
      (failed = true ↔ ∃ n ∈ s.nd.cache.val, n.address = core.num.U128.from_be_bytes a ∧
        n.failed = true ∧ s.now.val < n.deadline.val) := by
  obtain ⟨place, failed, read_post⟩ := resolution_failed6_read s a
  have readPlace := read_post.place_run
  have run := read_post.run
  have check := read_post.check
  obtain ⟨hit, hit_post⟩ := nd_place_spec s.nd (core.num.U128.from_be_bytes a)
  have choose := hit_post.run
  have bound := hit_post.idx_le
  have found := hit_post.found
  have absent := hit_post.absent
  rw [readPlace, ok.injEq] at choose
  have samePlace : hit = place := choose.symm
  subst hit
  have size : s.nd.cache.val.length = 8 := s.nd.cache.property
  refine ⟨failed, run, ?_⟩
  rw [check]
  constructor
  · rintro ⟨row, selected, status, deadline⟩
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    obtain ⟨_, other, readOther, address⟩ := found (by omega)
    rw [selected] at readOther
    obtain rfl := Option.some.inj readOther
    exact ⟨row, List.mem_of_getElem? selected, address, status, deadline⟩
  · rintro ⟨row, mem, address, status, deadline⟩
    obtain ⟨j, jBound, rfl⟩ := List.getElem_of_mem mem
    have here := List.getElem?_eq_getElem jBound
    have slot : place.val < 8 := by
      by_contra notInside
      exact (absent (by omega)).resolve_left nonzero j (by omega) _ here address
    obtain ⟨_, other, selected, otherAddress⟩ := found slot
    have same : place.val = j := by
      by_contra different
      exact inv.cache_nodup place.val j slot (by omega) different other _ selected here
        (otherAddress ▸ nonzero) (address ▸ nonzero) (otherAddress.trans address.symm)
    rw [same, here] at selected
    obtain rfl := Option.some.inj selected
    exact ⟨_, by rw [same]; exact here, status, deadline⟩

theorem nd_entry_spec (addr : U128) :
    ∃ oe, nd.Nd.entry Mem ndState addr = ok oe ∧
      (∀ en, oe = some en → addr ≠ 0#u128 ∧
        ∃ i < 8, ∃ n, ndState.cache.val[i]? = some n ∧ n.address = addr ∧ n.entry = en ∧ n.failed = false) ∧
      (oe = none → addr = 0#u128 ∨
        (∀ j < 8, ∀ n, ndState.cache.val[j]? = some n → n.address ≠ addr) ∨
        ∃ i < 8, ∃ n, ndState.cache.val[i]? = some n ∧ n.address = addr ∧ n.failed = true) := by
  obtain ⟨idx, place_post⟩ := nd_place_spec ndState addr
  have hpl := place_post.run
  have hile := place_post.idx_le
  have hfound := place_post.found
  have hnone := place_post.absent
  have hlen8 : (Slice.len ndState.cache.to_slice).val = 8 := by
    simp [Array.val_to_slice, ndState.cache.property]
  by_cases heq : idx = Slice.len ndState.cache.to_slice
  · have h8 : idx.val = 8 := by rw [heq, hlen8]
    refine ⟨none, ?_, (fun _ h => by cases h), fun _ => ?_⟩
    swap
    · exact (hnone h8).imp_right Or.inl
    unfold nd.Nd.entry
    rw [hpl, Std.bind_ok, mem_cache_ref, Std.bind_ok]
    simp only [heq, ↓reduceIte]
  · have hlt : idx.val < 8 := by
      have hne : idx.val ≠ (Slice.len ndState.cache.to_slice).val := fun e => heq (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨hnz, n, hn, hna⟩ := hfound hlt
    obtain ⟨n', hn', hn'_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec ndState.cache.to_slice idx
        (by simp [Slice.length, Array.val_to_slice, ndState.cache.property]; exact hlt))
    have hn'_is_n : n' = n := by
      have h8c : ndState.cache.val.length = 8 := ndState.cache.property
      have h1 := List.getElem?_eq_getElem (l := ndState.cache.val) (i := idx.val) (by omega)
      rw [hn] at h1
      have h2 : n' = ndState.cache.val[idx.val]'(by omega) := by simpa [Array.val_to_slice] using hn'_eq
      rw [h2]; exact (Option.some.inj h1).symm
    rw [hn'_is_n] at hn'
    cases failed : n.failed with
    | false =>
      refine ⟨some n.entry, ?_, ?_, fun h => by cases h⟩
      · unfold nd.Nd.entry
        rw [hpl, Std.bind_ok, mem_cache_ref, Std.bind_ok]
        simp only [heq, ↓reduceIte, hn', Std.bind_ok, failed, Bool.false_eq_true]
      · rintro en ⟨rfl⟩
        exact ⟨hnz, idx.val, hlt, n, hn, hna, rfl, failed⟩
    | true =>
      refine ⟨none, ?_, (fun _ h => by cases h),
        fun _ => Or.inr (Or.inr ⟨idx.val, hlt, n, hn, hna, failed⟩)⟩
      unfold nd.Nd.entry
      rw [hpl, Std.bind_ok, mem_cache_ref, Std.bind_ok]
      simp only [heq, ↓reduceIte, hn', Std.bind_ok, failed]

theorem nd_entry_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) {oe : Option nd.Entry}
    (he : nd.Nd.entry Mem s.nd addr = ok oe) (hnz : addr ≠ 0#u128) :
    q.nd.cache (ip6Of addr) = oe.map readEntry := by
  obtain ⟨oe', he', hsome, hnone⟩ := nd_entry_spec s.nd addr
  rw [he, ok.injEq] at he'; subst he'
  have hcache8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  cases oe with
  | none =>
    rcases (hnone rfl).resolve_left hnz with hall | ⟨i, hi, n, hn, hna, failed⟩
    · rw [inv.cache_eq (ip6Of addr)]
      have hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of addr)) = none := by
        rw [List.find?_eq_none]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
        intro _ hip
        exact hall j (by omega) _ (List.getElem?_eq_getElem hj) (ip6Of_inj hip)
      rw [hfind]; rfl
    · simpa [failed] using nd_model_read_at inv addr hnz hi hn hna
  | some en =>
    obtain ⟨-, i, hi, n, hn, hna, rfl, live⟩ := hsome en rfl
    simpa [live] using nd_model_read_at inv addr hnz hi hn hna

theorem nd_resolved_spec (addr : U128) :
    ∃ om, nd.Nd.resolved Mem ndState addr = ok om ∧
      (∀ m, om = some m → ∃ en, nd.Nd.entry Mem ndState addr = ok (some en) ∧
        en.reach ≠ .Incomplete ∧ m = en.link) ∧
      (om = none → ∃ oe, nd.Nd.entry Mem ndState addr = ok oe ∧
        (oe = none ∨ ∃ en, oe = some en ∧ en.reach = .Incomplete)) := by
  obtain ⟨oe, he, -, -⟩ := nd_entry_spec ndState addr
  cases oe with
  | none =>
    refine ⟨none, ?_, (fun _ h => by cases h), fun _ => ⟨none, he, Or.inl rfl⟩⟩
    unfold nd.Nd.resolved; rw [he, Std.bind_ok]
  | some en =>
    cases hr : en.reach with
    | Incomplete =>
      refine ⟨none, ?_, (fun _ h => by cases h), fun _ => ⟨some en, he, Or.inr ⟨en, rfl, hr⟩⟩⟩
      unfold nd.Nd.resolved; rw [he, Std.bind_ok]; simp [hr]
    | Reachable | Stale | Delay | Probe =>
      refine ⟨some en.link, ?_, ?_, (fun h => by cases h)⟩
      · unfold nd.Nd.resolved; rw [he, Std.bind_ok]; simp [hr]
      · intro m hm; cases hm; exact ⟨en, he, by simp [hr], rfl⟩

def isActiveNb (n : nd.Neighbour6) : Bool :=
  n.address != 0#u128 && decide (n.failed ≠ true) && match n.entry.reach with
    | .Incomplete | .Delay | .Probe => true
    | _ => false

/-- The native active-entry count excludes cooled rows. -/
def liveActiveCount (cache : List nd.Neighbour6) : Nat := cache.countP isActiveNb

theorem liveActiveCount_le (cache : List nd.Neighbour6) : liveActiveCount cache ≤ activeCount cache := by
  apply List.countP_mono_left
  intro n _ active
  unfold isActiveNb at active
  rw [show decide (n.failed ≠ true) = !n.failed by cases n.failed <;> rfl] at active
  exact active

theorem nd_active_count_loop_spec (cache : Slice nd.Neighbour6) (cnt k : Usize)
    (hlen : cache.val.length = 8) (hk : k.val ≤ 8)
    (hcnt : cnt.val + (cache.val.drop k.val).countP isActiveNb ≤ 8) :
    ∃ res, nd.Nd.active_count_loop cache cnt k = ok res ∧
      res.val = cnt.val + (cache.val.drop k.val).countP isActiveNb := by
  suffices ∀ (m : Nat) (cnt k : Usize), k.val ≤ 8 → 8 - k.val = m →
      cnt.val + (cache.val.drop k.val).countP isActiveNb ≤ 8 →
      ∃ res, nd.Nd.active_count_loop cache cnt k = ok res ∧
        res.val = cnt.val + (cache.val.drop k.val).countP isActiveNb from
    this (8 - k.val) cnt k hk rfl hcnt
  intro m
  induction m with
  | zero =>
    intro cnt k hk hdiff hcnt
    have hkeq : k.val = 8 := by omega
    have hlt : ¬ (k < Slice.len cache) := by
      intro h; have : k.val < (Slice.len cache).val := by scalar_tac
      simp only [Slice.len_val, Slice.length, hlen] at this; omega
    have hdrop : cache.val.drop k.val = [] := List.drop_of_length_le (by omega)
    refine ⟨cnt, ?_, by rw [hdrop]; simp⟩
    unfold nd.Nd.active_count_loop; simp only [hlt, ↓reduceIte]
  | succ m ih =>
    intro cnt k hk hdiff hcnt
    have hklt : k.val < 8 := by omega
    have hlt : k < Slice.len cache := by
      have hlen8 : (Slice.len cache).val = 8 := by simp [hlen]
      scalar_tac
    obtain ⟨n, hn, hn_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache k (by simp [Slice.length, hlen]; exact hklt))
    have hdrop : cache.val.drop k.val = n :: cache.val.drop (k.val + 1) := by
      rw [hn_eq]; exact List.drop_eq_getElem_cons (by omega)
    rw [hdrop, List.countP_cons] at hcnt ⊢
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    cases ha : isActiveNb n with
    | true =>
      simp only [ha, ↓reduceIte] at hcnt ⊢
      obtain ⟨cnt1, hcnt1, hcnt1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := cnt) (y := 1#usize) (by scalar_tac))
      have hcnt1_eq : cnt1.val = cnt.val + 1 := hcnt1v
      obtain ⟨res, hrec, hresv⟩ := ih cnt1 k1 (by omega) (by omega) (by rw [hk1_eq]; omega)
      refine ⟨res, ?_, by rw [hk1_eq] at hresv; omega⟩
      unfold nd.Nd.active_count_loop
      simp only [hlt, ↓reduceIte, hn, Std.bind_ok]
      cases hr : n.entry.reach <;> (
        simp only [isActiveNb, hr, Bool.and_true, Bool.and_false] at ha
        simp only [Std.bind_ok, Bool.and_true, Bool.and_false]
        simp only [ha, ↓reduceIte, hcnt1, Std.bind_ok, hk1]
        exact hrec)
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt ⊢
      obtain ⟨res, hrec, hresv⟩ := ih cnt k1 (by omega) (by omega) (by rw [hk1_eq]; omega)
      refine ⟨res, ?_, by rw [hk1_eq] at hresv; exact hresv⟩
      unfold nd.Nd.active_count_loop
      simp only [hlt, ↓reduceIte, hn, Std.bind_ok]
      cases hr : n.entry.reach <;> (
        simp only [isActiveNb, hr, Bool.and_true, Bool.and_false] at ha
        simp only [Std.bind_ok, Bool.and_true, Bool.and_false]
        simp only [ha, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1]
        exact hrec)

theorem nd_active_count_spec :
    ∃ cnt, nd.Nd.active_count Mem ndState = ok cnt ∧ cnt.val = liveActiveCount ndState.cache.val := by
  have hle8 : (ndState.cache.to_slice.val.drop 0).countP isActiveNb ≤ 8 := by
    have := List.countP_le_length (p := isActiveNb) (l := ndState.cache.val)
    simp only [List.drop_zero, Array.val_to_slice, ndState.cache.property] at this ⊢
    exact this
  obtain ⟨cnt, hloop, hcntv⟩ := nd_active_count_loop_spec ndState.cache.to_slice 0#usize 0#usize
    (by simp [Array.val_to_slice, ndState.cache.property]) (by decide) (by simpa using hle8)
  refine ⟨cnt, ?_, ?_⟩
  · unfold nd.Nd.active_count
    simp only [array_as_ref_eq, Std.bind_ok]
    exact hloop
  · have h0 : (0#usize).val = 0 := rfl
    rw [h0, Nat.zero_add, Array.val_to_slice, List.drop_zero] at hcntv
    exact hcntv

end NdState

/-! ### `destination_v6_spec`, `stale_would_fill_active_spec`, `header_v6_spec` -/

theorem from_be_bytes_get (a : Std.Array U8 16#usize) (j : Nat) (hj : j < 16) :
    (ip6Of (core.num.U128.from_be_bytes a))[j] =
      _root_.Link.ofWire (a.val[j]'(by have h16 : a.val.length = 16 := a.property; omega)) := by
  have h1 := congrArg (fun l => l[j]?) (ip6Of_from_be_bytes a)
  have hlen : a.val.length = 16 := a.property
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hj),
      List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, Option.some.injEq] at h1
  simpa [Vector.getElem_toList] using h1

theorem isMulticast_from_be_bytes (a : Std.Array U8 16#usize) :
    _root_.Link.Nd.isMulticast (ip6Of (core.num.U128.from_be_bytes a)) = true ↔
      a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega) = 255#u8 := by
  unfold _root_.Link.Nd.isMulticast
  rw [from_be_bytes_get a 0 (by decide), beq_iff_eq]
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    have h1 := congrArg UInt8.toNat h
    have hlt := (a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega)).hBounds
    simp only [_root_.Link.ofWire, UInt8.toNat_ofNat, UScalarTy.numBits] at h1 hlt
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    simpa using h1
  · intro h; rw [h]; rfl

theorem multicastMac_from_be_bytes (a : Std.Array U8 16#usize) :
    let ha : a.val.length = 16 := a.property
    macOf (Std.Array.make 6#usize [51#u8, 51#u8, a.val[12]'(by omega), a.val[13]'(by omega),
        a.val[14]'(by omega), a.val[15]'(by omega)]) =
      _root_.Link.Nd.multicastMac (ip6Of (core.num.U128.from_be_bytes a)) := by
  intro ha
  apply Vector.ext
  intro j hj
  interval_cases j <;>
    simp [macOf, _root_.Link.Nd.multicastMac, from_be_bytes_get, _root_.Link.ofWire]

theorem destination_v6_spec (s : ArrayLink) (a : Std.Array U8 16#usize)
    (h1280 : 1280 ≤ s.device_mtu.val) :
    let ha : a.val.length = 16 := a.property
    ∃ om, Link.destination Mem s (.V6 a) = ok om ∧
      (a.val[0]'(by omega) = 255#u8 → ∃ macArr, om = some macArr ∧
        macOf macArr = _root_.Link.Nd.multicastMac (ip6Of (core.num.U128.from_be_bytes a))) ∧
      (a.val[0]'(by omega) ≠ 255#u8 →
        Link.destination Mem s (.V6 a) = nd.Nd.resolved Mem s.nd (core.num.U128.from_be_bytes a)) := by
  intro ha
  have hdis_f := LinkEffect.ipv6_disabled_false Mem s h1280
  obtain ⟨b0, hb0, hb0_eq⟩ := LinkStationSend.ok_of_spec
    (Array.index_usize_spec a 0#usize (by simp [ha]))
  by_cases hff : a.val[0]'(by omega) = 255#u8
  · have hb0_ff : b0 = 255#u8 := by rw [hb0_eq]; exact hff
    obtain ⟨b12, hb12, hb12_eq⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec a 12#usize (by simp [ha]))
    obtain ⟨b13, hb13, hb13_eq⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec a 13#usize (by simp [ha]))
    obtain ⟨b14, hb14, hb14_eq⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec a 14#usize (by simp [ha]))
    obtain ⟨b15, hb15, hb15_eq⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec a 15#usize (by simp [ha]))
    let macArr := Std.Array.make 6#usize [51#u8, 51#u8, b12, b13, b14, b15]
    refine ⟨some macArr, ?_, ?_, fun h => absurd hff h⟩
    · unfold Link.destination Link.destination_slot
      dsimp only
      rw [hdis_f, Std.bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, hb0, Std.bind_ok, hb0_ff, hb12, hb13, hb14, hb15,
        macArr, Std.uncurry_apply_pair]
    · intro _
      refine ⟨macArr, rfl, ?_⟩
      simpa [macArr, hb12_eq, hb13_eq, hb14_eq, hb15_eq] using multicastMac_from_be_bytes a
  · have hb0_ne : b0 ≠ 255#u8 := by rw [hb0_eq]; exact hff
    obtain ⟨om, hom, -, -⟩ := nd_resolved_spec s.nd (core.num.U128.from_be_bytes a)
    have hrun : Link.destination Mem s (.V6 a) = ok om := by
      unfold Link.destination Link.destination_slot
      dsimp only
      rw [hdis_f, Std.bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, hb0, Std.bind_ok, hb0_ne, lift, hom,
        Std.uncurry_apply_pair]
    refine ⟨om, hrun, fun h => absurd h hff, fun _ => by rw [hrun, hom]⟩

theorem stale_would_fill_active_spec (s : ArrayLink) (a : Std.Array U8 16#usize) :
    let ha : a.val.length = 16 := a.property
    ∃ b, Link.stale_would_fill_active Mem s (.V6 a) = ok b ∧
      (b = true ↔ a.val[0]'(by omega) ≠ 255#u8 ∧
        (∃ en, nd.Nd.entry Mem s.nd (core.num.U128.from_be_bytes a) = ok (some en) ∧
          (en.reach = .Stale ∨ en.reach = .Reachable)) ∧
        liveActiveCount s.nd.cache.val + 1 ≥ 8) := by
  intro ha
  obtain ⟨b0, hb0, hb0_eq⟩ := LinkStationSend.ok_of_spec
    (Array.index_usize_spec a 0#usize (by simp [ha]))
  by_cases hff : a.val[0]'(by omega) = 255#u8
  · have hb0_ff : b0 = 255#u8 := by rw [hb0_eq]; exact hff
    refine ⟨false, ?_, ?_⟩
    · unfold Link.stale_would_fill_active
      simp only [hb0, Std.bind_ok, hb0_ff, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and]; intro h; exact absurd hff h
  · have hb0_ne : b0 ≠ 255#u8 := by rw [hb0_eq]; exact hff
    obtain ⟨oe, hoe, -, -⟩ := nd_entry_spec s.nd (core.num.U128.from_be_bytes a)
    cases oe with
    | none =>
      refine ⟨false, ?_, ?_⟩
      · unfold Link.stale_would_fill_active
        simp only [hb0, Std.bind_ok, hb0_ne, ↓reduceIte, lift, hoe]
      · simp only [Bool.false_eq_true, false_iff, not_and]
        rintro - ⟨en, hen, -⟩; rw [hoe, ok.injEq] at hen; cases hen
    | some en =>
      obtain ⟨cnt, hcnt, hcntv⟩ := nd_active_count_spec s.nd
      have hcnt_le8 : cnt.val ≤ 8 := by
        rw [hcntv]; unfold liveActiveCount
        have := List.countP_le_length (l := s.nd.cache.val) (p := isActiveNb)
        rw [s.nd.cache.property] at this; exact this
      obtain ⟨cnt1, hcnt1, hcnt1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := cnt) (y := 1#usize) (by scalar_tac))
      have hcnt1_eq : cnt1.val = liveActiveCount s.nd.cache.val + 1 := by
        have : cnt1.val = cnt.val + 1 := hcnt1v
        omega
      let isStale : Bool := match en.reach with | .Stale | .Reachable => true | _ => false
      refine ⟨isStale && decide (cnt1 ≥ 8#usize), ?_, ?_⟩
      · unfold Link.stale_would_fill_active
        simp only [hb0, Std.bind_ok, hb0_ne, ↓reduceIte, lift, hoe]
        cases hr : en.reach <;> simp only [hr, isStale, Std.bind_ok, hcnt, hcnt1, nd_cache_len_spec]
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hst, hge⟩
          refine ⟨hff, ⟨en, hoe, ?_⟩, ?_⟩
          · dsimp only [isStale] at hst; cases hr : en.reach <;> simp [hr] at hst ⊢
          · have : cnt1.val ≥ (8#usize).val := by scalar_tac
            simp at this; omega
        · rintro ⟨-, ⟨en', hen', hr'⟩, hge⟩
          rw [hoe, ok.injEq] at hen'; cases hen'
          refine ⟨by rcases hr' with h | h <;> simp [isStale, h], ?_⟩
          have : cnt1.val ≥ (8#usize).val := by simp; omega
          scalar_tac

/-- A live cooldown causes the native header to refuse an unresolved IPv6
next hop before checking for an assigned or tentative source. -/
theorem header_v6_cooldown (s : ArrayLink) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (hhop : rq.next_hop = .V6 a) (hmed : s.medium = .Ethernet)
    (h1280 : 1280 ≤ s.device_mtu.val)
    (fits : ¬ rq.bytes > s.nd.link_mtu)
    (nonzero : core.num.U128.from_be_bytes a ≠ 0#u128)
    (notLoopback : core.num.U128.from_be_bytes a ≠ 1#u128)
    (unresolved : Link.destination Mem s (.V6 a) = ok none)
    (cooling : Link.resolution_failed Mem s (.V6 a) = ok true) :
    LinkEffect.headerAnswer Mem s rq =
      ok (.Never .LocalNetwork) := by
  have hnot_lt : ¬ s.device_mtu < nd.MIN_LINK_MTU := by
    intro hlt
    have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt
    simp [nd.MIN_LINK_MTU] at this; omega
  have within : ¬ rq.bytes > LinkEffect.sendMtu s rq.next_hop := by rw [hhop]; exact fits
  have usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128) := by
    rintro (h | h)
    · exact nonzero h
    · exact notLoopback h
  exact (LinkEffect.header_effect Mem s rq _).mpr (.v6 hnot_lt within hmed hhop (.failed usable unresolved cooling))

/-- What `header_v6_spec` gives about `o`. -/
structure HeaderV6SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize) (o : fictionet_core.layer.Sending fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal) : Prop where
  run : LinkEffect.headerAnswer Mem s rq = ok o
  now : (∀ hd, o = .Now hd →
      hd = ⟨HEADER, (), MIN_FRAME⟩ ∧
      rq.bytes.val ≤ s.nd.link_mtu.val ∧
      core.num.U128.from_be_bytes a ≠ 0#u128 ∧
      core.num.U128.from_be_bytes a ≠ 1#u128 ∧
      (∃ toMac, Link.destination Mem s (.V6 a) = ok (some toMac)) ∧
      Link.stale_would_fill_active Mem s (.V6 a) = ok false)
  later : (o = .Later →
      rq.bytes.val ≤ s.nd.link_mtu.val ∧
      ((Link.stale_would_fill_active Mem s (.V6 a) = ok true ∧ activeCount s.nd.cache.val = 7) ∨
       (Link.destination Mem s (.V6 a) = ok none ∧
        let addr := core.num.U128.from_be_bytes a
        addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
        (∃ src, nd.Nd.assigned_source Mem s.nd = ok src ∧
          (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s.nd = ok true)))))
  never : (∀ f, o = .Never f →
      _root_.Link.Calls.Step c q
        (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)) q)

theorem header_v6_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a)
    (serial : q.nd.resolutionSerial = s.resolution_serial.val)
    (issued : ∀ row ∈ s.nd.cache.val, row.address ≠ 0#u128 → row.failed = false →
      row.entry.reach = .Incomplete → row.resolution ≠ 0#u64) :
    ∃ o, HeaderV6SpecPost c s q rq a o := by
  have ha16 : a.val.length = 16 := a.property
  have h1280 : 1280 ≤ s.device_mtu.val := Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2
  have hnot_lt : ¬ s.device_mtu < nd.MIN_LINK_MTU := by
    intro hlt
    have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt
    simp [nd.MIN_LINK_MTU] at this; omega
  have hnot_dis : ¬ LinkEffect.v6DisabledHop s rq.next_hop := fun ⟨_, hlt⟩ => hnot_lt hlt
  have ofRun := fun o => (LinkEffect.header_effect Mem s rq o).mpr
  by_cases hbig : rq.bytes > s.nd.link_mtu
  · refine ⟨.Never (.TooLarge (LinkEffect.sendMtu s rq.next_hop)), ?_⟩
    refine { run := ofRun _ (.tooLarge hnot_dis (by rw [hhop]; exact hbig))
             now := fun _ h => by cases h
             later := fun h => by cases h
             never := fun f hf => ?_ }
    cases hf
    have hgt : q.nd.vars.linkMtu < rq.bytes.val := by
      rw [inv.vars_eq]; scalar_tac
    exact ⟨Or.inl ⟨rfl, Or.inr ⟨by simp [ha16], hgt⟩⟩, rfl⟩
  · have within : ¬ rq.bytes > LinkEffect.sendMtu s rq.next_hop := by rw [hhop]; exact hbig
    have hle_mtu : rq.bytes.val ≤ s.nd.link_mtu.val := by
      have : ¬ (rq.bytes.val > s.nd.link_mtu.val) := fun hc => hbig (by scalar_tac)
      omega
    let addr := core.num.U128.from_be_bytes a
    by_cases hspec : (addr = 0#u128) || (addr = 1#u128)
    · refine ⟨.Never .LocalNetwork, { run := (ofRun _ (.v6 hnot_lt within inv.medium hhop
                                        (.special (by simpa using hspec)))),
                                      now := (fun _ h => by cases h),
                                      later := (fun h => by cases h),
                                      never := fun f hf => ?_ }⟩
      · cases hf
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hspec
        have hnot_mcast : _root_.Link.Nd.isMulticast (ip6Of addr) = false := by
          rcases hspec with h0 | h1
          · rw [h0, ip6Of_zero]; decide
          · rw [h1, ip6Of_one]; decide
        rcases hspec with h0 | h1
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, ip6Of addr, ip6Of_from_be_bytes a,
            hnot_mcast, Or.inl (by rw [h0, ip6Of_zero])⟩)), rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, ip6Of addr, ip6Of_from_be_bytes a,
            hnot_mcast, Or.inr (Or.inl (by rw [h1, ip6Of_one]))⟩)), rfl⟩
    · have hne0 : addr ≠ 0#u128 := fun h0 => hspec (by simp [h0])
      have hne1 : addr ≠ 1#u128 := fun h1 => hspec (by simp [h1])
      have usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128) := by
        rintro (h | h)
        · exact hne0 h
        · exact hne1 h
      obtain ⟨om, hdst, hmcast_dst, hunicast_dst⟩ := destination_v6_spec s a h1280
      cases om with
      | some toMac =>
        obtain ⟨b2, hst, hst_iff⟩ := stale_would_fill_active_spec s a
        cases b2 with
        | true =>
          have hac7 : activeCount s.nd.cache.val = 7 := by
            obtain ⟨_, ⟨en, hen_ok, hrc_en⟩, hge⟩ := hst_iff.mp rfl
            have hcount := liveActiveCount_le s.nd.cache.val
            have hlt : activeCount s.nd.cache.val < 8 := by
              obtain ⟨r, hr_ok, hsome, -⟩ := nd_entry_spec s.nd (core.num.U128.from_be_bytes a)
              rw [hen_ok, ok.injEq] at hr_ok; subst hr_ok
              obtain ⟨-, i, -, nb, hnb_get, -, hnb_en, -⟩ := hsome en rfl
              have hle : activeCount s.nd.cache.val ≤ s.nd.cache.val.length := List.countP_le_length
              have hne : activeCount s.nd.cache.val ≠ s.nd.cache.val.length := by
                intro heq
                have hall := List.countP_eq_length.mp heq nb (List.mem_of_getElem? hnb_get)
                rw [hnb_en] at hall
                rcases hrc_en with h | h <;> simp [h] at hall
              have hlen8 : s.nd.cache.val.length = 8 := s.nd.cache.property
              omega
            omega
          exact ⟨.Later, { run := ofRun _ (.v6 hnot_lt within inv.medium hhop (.stale usable hdst hst)),
                            now := (fun _ h => by cases h),
                            later := fun _ => ⟨hle_mtu, Or.inl ⟨hst, hac7⟩⟩,
                            never := (fun _ h => by cases h) }⟩
        | false =>
          refine ⟨.Now ⟨HEADER, (), MIN_FRAME⟩, { run := (ofRun _ (.v6 hnot_lt within inv.medium hhop
                                                    (.resolved usable hdst hst))),
                                                  now := ?_,
                                                  later := (fun h => by cases h),
                                                  never := (fun _ h => by cases h) }⟩
          · intro hd hhd; cases hhd
            exact ⟨rfl, hle_mtu, hne0, hne1, ⟨toMac, hdst⟩, hst⟩
      | none =>
        have ha0_ne : a.val[0]'(by omega) ≠ 255#u8 := by
          intro hff
          obtain ⟨macArr, hsome, -⟩ := hmcast_dst hff
          cases hsome
        have hnot_mcast : _root_.Link.Nd.isMulticast (ip6Of addr) = false := by
          cases hm : _root_.Link.Nd.isMulticast (ip6Of addr)
          · rfl
          · exact absurd ((isMulticast_from_be_bytes a).mp hm) ha0_ne
        have hdiv_ne : addr.val / 2 ^ 120 ≠ 0xff := by
          rw [isMulticast_ip6Of, decide_eq_false_iff_not] at hnot_mcast
          exact hnot_mcast
        have hres_none : nd.Nd.resolved Mem s.nd addr = ok none := by
          rw [← hunicast_dst ha0_ne, hdst]
        obtain ⟨coolingNow, cooling, seen⟩ := resolution_failed6_lookup inv a hne0
        cases coolingNow with
        | true =>
          refine ⟨.Never .LocalNetwork, { run := (header_v6_cooldown s rq a hhop inv.medium h1280
                                              hbig hne0 hne1 hdst cooling),
                                          now := (fun _ h => by cases h),
                                          later := (fun h => by cases h),
                                          never := ?_ }⟩
          intro f hf
          cases hf
          obtain ⟨row, member, address, failed, live⟩ := seen.mp rfl
          obtain ⟨index, inside, selected⟩ := List.getElem_of_mem member
          have size : s.nd.cache.val.length = 8 := s.nd.cache.property
          have selectedRow : s.nd.cache.val[index]? = some row := List.getElem?_eq_some_iff.mpr ⟨inside, selected⟩
          have noneCached : q.nd.cache (ip6Of addr) = none := by
            simpa [failed] using nd_model_read_at inv addr hne0 (by omega) selectedRow address
          have active : q.nd.CoolingDown (ip6Of addr) q.arp.clock := by
            rw [inv.clock_eq]
            exact (inv.nd_coolingDown_iff addr hne0).mpr ⟨row, member, address, failed, live⟩
          refine ⟨Or.inr (Or.inr (Or.inr ⟨rfl, ip6Of addr, ip6Of_from_be_bytes a,
            hnot_mcast, Or.inr (Or.inr ⟨by simp [noneCached], Or.inr ⟨noneCached, Or.inl active⟩⟩)⟩)), rfl⟩
        | false =>
          obtain ⟨ome, readMac, _, missingMac⟩ := nd_resolved_spec s.nd addr
          rw [hres_none, ok.injEq] at readMac
          subst ome
          obtain ⟨oe, entryRead, unresolved⟩ := missingMac rfl
          have cacheRead := nd_entry_stateInv inv addr entryRead hne0
          by_cases room : LinkEffect.ResolutionRoom Mem s a
          · -- A fresh token is available or this send already has a live episode.
            obtain ⟨src, hsrc, -⟩ := nd_assigned_source_spec s.nd inv.own_len_le
            obtain ⟨btent, htent, -⟩ := nd_has_tentative_spec s.nd inv.own_len_le
            by_cases href_cond : (src = 0#u128) && (¬ btent)
            · have noSource : src = 0#u128 ∧ btent = false := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at href_cond
                obtain ⟨noAddress, notTentative⟩ := href_cond
                exact ⟨noAddress, by simpa using notTentative⟩
              refine ⟨.Never .LocalNetwork, { run := (ofRun _ (.v6 hnot_lt within inv.medium hhop
                                                (.noSource usable hdst cooling room hsrc htent noSource))),
                                              now := (fun _ h => by cases h),
                                              later := (fun h => by cases h),
                                              never := fun f hf => ?_ }⟩
              · cases hf
                have hcache_ok : match q.nd.cache (ip6Of addr) with
                    | some en => en.reach = .incomplete
                    | none => true := by
                  obtain ⟨om', hom', -, hres_none'⟩ := nd_resolved_spec s.nd addr
                  rw [hres_none, ok.injEq] at hom'; subst hom'
                  obtain ⟨oe, hoe, hoe_cases⟩ := hres_none' rfl
                  rw [nd_entry_stateInv inv addr hoe hne0]
                  rcases hoe_cases with rfl | ⟨en, rfl, hinc⟩
                  · rfl
                  · simp [readEntry, readReach, hinc]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at href_cond
                obtain ⟨hsrc0, hbf⟩ := href_cond
                refine ⟨Or.inr (Or.inr (Or.inr ⟨rfl, ip6Of addr, ip6Of_from_be_bytes a, hnot_mcast,
                  Or.inr (Or.inr ⟨hcache_ok, Or.inl ⟨?_, ?_⟩⟩)⟩)), rfl⟩
                · rintro ⟨x, hx⟩
                  have hno := (assigned_source_iff_assigned inv hsrc).2 hsrc0 x
                  rw [hx] at hno; cases hno
                · intro hown_t
                  exact hbf ((nd_has_tentative_iff_own inv htent).2 hown_t)
            · have hcond_neg : src ≠ 0#u128 ∨ btent = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at href_cond
                by_cases hs0 : src = 0#u128
                · right; cases hb : btent
                  · exact absurd ⟨hs0, by simp [hb]⟩ href_cond
                  · rfl
                · exact Or.inl hs0
              have someSource : ¬ (src = 0#u128 ∧ btent = false) := by
                rintro ⟨hs0, hb0⟩
                apply href_cond
                simp [hs0, hb0]
              refine ⟨.Later, { run := (ofRun _ (.v6 hnot_lt within inv.medium hhop
                                  (.waiting usable hdst cooling room hsrc htent someSource))),
                                now := (fun _ h => by cases h),
                                later := fun _ => ?_,
                                never := (fun _ h => by cases h) }⟩
              · refine ⟨hle_mtu, Or.inr ⟨hdst, hne0, hne1, hdiv_ne, src, hsrc, ?_⟩⟩
                rcases hcond_neg with hs_nz | hbt
                · exact Or.inl hs_nz
                · exact Or.inr (by rw [← hbt]; exact htent)

          · have exhausted : s.resolution_serial = core.num.U64.MAX := by
              by_contra available
              exact room (Or.inl available)
            have noEntry : oe = none := by
              rcases unresolved with absent | ⟨entry, selected, incomplete⟩
              · exact absent
              · obtain ⟨oe', read, found, _⟩ := nd_entry_spec s.nd addr
                have same := Library.ok_inj (read.symm.trans entryRead)
                rw [same, selected] at found
                obtain ⟨_, i, hi, row, readRow, rowAddress, rowEntry, live⟩ := found entry rfl
                obtain ⟨index, placement⟩ := nd_place_spec s.nd addr
                have hit : index.val < 8 := by
                  by_contra missing
                  exact (placement.absent (by have := placement.idx_le; omega)).resolve_left hne0
                    i hi row readRow rowAddress
                obtain ⟨_, row', atIndex, sameAddress⟩ := placement.found hit
                have sameIndex : index.val = i := by
                  by_contra distinct
                  exact inv.cache_nodup index.val i hit hi distinct row' row atIndex readRow
                    (sameAddress ▸ hne0) (rowAddress ▸ hne0) (sameAddress.trans rowAddress.symm)
                have sameRow : row' = row := by
                  rw [sameIndex, readRow] at atIndex
                  exact (Option.some.inj atIndex).symm
                subst row'
                have reach : row.entry.reach = .Incomplete := rowEntry ▸ incomplete
                have nonzero := issued row (List.mem_of_getElem? readRow) (rowAddress ▸ hne0) live reach
                have resolves := LinkEffect.resolving6_at s addr index row placement.run atIndex live reach nonzero
                exact False.elim (room (Or.inr ⟨row.resolution, resolves⟩))
            have absent : Link.resolving6 Mem s addr = ok none := by
              obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s
                { next_hop := .V6 a, bytes := 0#u32, tos := 0#u8 }
              have call : Link.resolving6 Mem s addr = ok token := by
                unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 at run
                simp only [lift, Std.bind_ok] at run
                obtain ⟨result, read, writeback⟩ := Library.bind_ok_inv run
                cases Library.ok_inj writeback
                exact read
              cases token with
              | none => exact call
              | some token => exact False.elim (room (Or.inr ⟨token, call⟩))
            have uncached : q.nd.cache (ip6Of addr) = none := by rw [cacheRead, noEntry]; rfl
            have serialMax : q.nd.resolutionSerial = 2 ^ 64 - 1 := by
              rw [serial, exhausted, LinkLayerState.u64_max_val, LinkLayerState.u64_max_nat]
            refine ⟨.Never .LocalNetwork, {
              run := ofRun _ (.v6 hnot_lt within inv.medium hhop (.exhausted usable hdst cooling exhausted absent))
              now := fun _ h => by cases h
              later := fun h => by cases h
              never := ?_ }⟩
            intro f hf
            cases hf
            exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, ip6Of addr, ip6Of_from_be_bytes a, hnot_mcast,
              Or.inr (Or.inr ⟨by simp [uncached], Or.inr
                ⟨uncached, Or.inr ⟨inv.bareIp_false, serialMax⟩⟩⟩)⟩)), rfl⟩

/-! ### `wrapping6_loop_spec` and `wrap_v6_eth_spec` -/

end LinkLayerNdWire
