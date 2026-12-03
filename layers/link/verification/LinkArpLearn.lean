import LinkArpCache

/-! # `learn`: RFC 826's merge and add in the link's ARP cache

`learn` with `Insert.No` merges a held pair (unless its link address was
updated less than `LOCK_MS` ago with another); with `Insert.Yes` it adds a
pair the cache does not hold, in the address's own place, a free one, or a
peer's (`place_for`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerArp

local instance : DecidableEq Kept := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

/-- The time a merged or added pair is held until. -/
abbrev heldUntil (s : ArrayLink) : U64 := core.num.U64.saturating_add s.now s.keep_ms

/-- The merge's lock: the place's link address was updated less than
`LOCK_MS` before `now` with another. -/
def MergeLocked (s : ArrayLink) (n : Neighbour) (link : Std.Array U8 6#usize) : Prop :=
  n.link.val ≠ link.val ∧
    s.now.val < (core.num.U64.saturating_add (core.num.U64.saturating_sub n.until s.keep_ms) LOCK_MS).val

theorem learn_no_spec (s : ArrayLink) (addr : U32) (link : Std.Array U8 6#usize)
    (ordinary : fictionet_layer_link.Link.arp_group4 Mem s addr = ok false) (wf : CacheWF s) :
    ∃ merged s', fictionet_layer_link.Link.learn Mem s addr link s.now .No = ok (merged, s') ∧
      (merged = false → s' = s ∧
        ∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) ∧
      (merged = true →
        ∃ idx : Usize, idx.val < 8 ∧ ∃ n, s.neighbours.val[idx.val]? = some n ∧
          n.kept = .Resolved ∧ n.address = addr ∧ s.now.val < n.until.val ∧
          ((MergeLocked s n link ∧ s' = s) ∨
           (¬ MergeLocked s n link ∧
            s' = { s with neighbours := s'.neighbours,
                          neighbour_hint := ⟨idx, addr, link, heldUntil s⟩ } ∧
            s'.neighbours.val = s.neighbours.val.set idx.val
              { n with link := link, «until» := heldUntil s }))) := by
  unfold fictionet_layer_link.Link.learn
  simp only [ordinary, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, neighbours_len_eq]
  obtain ⟨idx, hidx, hidx_le, hidx_ok, hidx_prev⟩ := place_of_wf s addr wf
  rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok]
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  have hnodup := wf.2.2.2
  by_cases hlt8 : idx.val < 8
  · obtain ⟨n, hn_get, hne, haddr⟩ := hidx_ok hlt8
    rw [hn_get]
    by_cases hheld : n.kept = .Resolved ∧ s.now.val < n.until.val
    · simp only [hheld, decide_true, ↓reduceIte, mem_nb_mut, array_as_mut_eq, bind_pair]
      obtain ⟨⟨n1, back_nb⟩, hmut, hn1v, hback_nb⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hlt8))
      have hn1_eq : n1 = n := by
        simp only [Array.val_to_slice] at hn1v
        rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hlt8)] at hn_get
        exact hn1v.trans (Option.some.inj hn_get)
      subst hn1_eq
      rw [hmut, bind_pair, LinkStationSend.array_ne, Std.bind_ok]
      have hback (v : Neighbour) : (arrayMutBack s.neighbours (back_nb v)).val = s.neighbours.val.set idx.val v := by
        have hbn : (back_nb v).val = s.neighbours.val.set idx.val v := by
          rw [hback_nb, slice_set_val, Array.val_to_slice]
        rw [arrayMutBack_val s.neighbours (back_nb v) (by rw [hbn, List.length_set, hnb8]; rfl), hbn]
      by_cases locked : MergeLocked s n1 link
      · have hcond : (decide (n1.link.val ≠ link.val) &&
            decide (s.now < core.num.U64.saturating_add (core.num.U64.saturating_sub n1.until s.keep_ms) LOCK_MS)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨locked.1, by have := locked.2; scalar_tac⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hsame : arrayMutBack s.neighbours (back_nb n1) = s.neighbours := by
          apply Std.Array.ext
          rw [hback n1]
          rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hlt8)] at hn_get
          rw [← Option.some.inj hn_get]
          exact List.set_getElem_self _
        refine ⟨true, s, ?_, (fun h => by cases h), fun _ => ⟨idx, hlt8, n1, hn_get, hheld.1, haddr, hheld.2, Or.inl ⟨locked, rfl⟩⟩⟩
        rw [hsame]
        simp
      · have hcond : ¬ (decide (n1.link.val ≠ link.val) &&
            decide (s.now < core.num.U64.saturating_add (core.num.U64.saturating_sub n1.until s.keep_ms) LOCK_MS)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          intro h
          exact locked ⟨h.1, by have := h.2; scalar_tac⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        let n_new : Neighbour := { n1 with link := link, «until» := heldUntil s }
        have hnew : (({ s with neighbours := arrayMutBack s.neighbours (back_nb n_new) } : ArrayLink).neighbours.val)[idx.val]? = some n_new := by
          simp only [hback n_new]
          exact List.getElem?_set_self (by rw [hnb8]; exact hlt8)
        rw [remember_neighbour_spec _ idx hlt8 n_new hnew, Std.bind_ok]
        let s' : ArrayLink := { s with
          neighbours := arrayMutBack s.neighbours (back_nb n_new)
          neighbour_hint := ⟨idx, n1.address, link, heldUntil s⟩ }
        refine ⟨true, s', rfl, (fun h => by cases h),
          fun _ => ⟨idx, hlt8, n1, hn_get, hheld.1, haddr, hheld.2, Or.inr ⟨locked, ?_, hback n_new⟩⟩⟩
        rw [← haddr]
    · simp only [hheld, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      refine ⟨false, s, rfl, fun _ => ⟨rfl, fun m hm hma hmh => ?_⟩, fun h => by cases h⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n := by
          rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
        rw [hmj] at hmh; exact hheld hmh
      · exact hnodup j idx.val hj8 hlt8 hji _ _ (List.getElem?_eq_getElem hj) hn_get
          (by rw [hmh.1]; decide) hne (hma.trans haddr.symm)
  · have hidx8 : idx.val = 8 := by omega
    have hnone : s.neighbours.val[idx.val]? = none := List.getElem?_eq_none (by rw [hnb8]; omega)
    rw [hnone]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    refine ⟨false, s, rfl, fun _ => ⟨rfl, fun m hm hma hmh => ?_⟩, fun h => by cases h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
    exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) (by rw [hmh.1]; decide) hma

theorem usize_max_val (a b : Usize) : (core.cmp.impls.OrdUsize.max a b).val = max a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.max]
  split <;> scalar_tac

/-- The row `learn` writes for a pair it adds: `before`'s request time and
origin, the pair resolved. -/
def addedRow (before : Neighbour) (addr : U32) (link : Std.Array U8 6#usize) («until» : U64) : Neighbour :=
  { before with kept := .Resolved, address := addr, link := link, «until» := «until», sent := 0#u8, want := .No }

/-- The tail of `learn` that adds a pair at the place `at1`. -/
theorem learn_tail_spec (s : ArrayLink) (address : U32) (link : Std.Array U8 6#usize) («until» : U64)
    (at1 : Usize) (hlt : at1.val < 8) (before : Neighbour) :
    ∃ s', (do
      let i ← at1 + 1#usize
      let i1 ← lift (core.cmp.impls.OrdUsize.max s.neighbours_used i)
      let (s0, as_mut_back) ←
        Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
      let s1 ← Slice.update s0 at1
        { before with kept := Kept.Resolved, address, link, «until», sent := 0#u8, want := Want.No }
      let t := as_mut_back s1
      let self1 ← fictionet_layer_link.Link.remember_neighbour Mem
        { s with neighbours := t, neighbours_used := i1 } at1
      ok (false, self1) : Result (Bool × ArrayLink)) = ok (false, s') ∧
      s'.neighbours.val = s.neighbours.val.set at1.val (addedRow before address link «until») ∧
      s'.neighbours_used.val = max s.neighbours_used.val (at1.val + 1) ∧
      s' = { s with
        neighbours := s'.neighbours
        neighbours_used := s'.neighbours_used
        neighbour_hint := ⟨at1, address, link, «until»⟩ } := by
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  obtain ⟨i, hi, hiv⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := at1) (y := 1#usize) (by scalar_tac))
  rw [hi, Std.bind_ok]
  simp only [lift, mem_nb_mut, array_as_mut_eq]
  simp only [bind_pair]
  simp only [Std.bind_ok]
  obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.neighbours.to_slice at1 (addedRow before address link «until»)
      (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hlt))
  have hsl1' : Slice.update s.neighbours.to_slice at1
      { before with kept := Kept.Resolved, address, link, «until», sent := 0#u8, want := Want.No } = ok sl1 := hsl1
  rw [hsl1', Std.bind_ok]
  have hval : (arrayMutBack s.neighbours sl1).val = s.neighbours.val.set at1.val (addedRow before address link «until») := by
    have hv : sl1.val = s.neighbours.val.set at1.val (addedRow before address link «until») := by
      rw [hsl1v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    rw [arrayMutBack_val s.neighbours sl1 (by rw [hv, List.length_set, hnb8]; rfl), hv]
  have hget : (({ s with
      neighbours := arrayMutBack s.neighbours sl1
      neighbours_used := core.cmp.impls.OrdUsize.max s.neighbours_used i } : ArrayLink).neighbours.val)[at1.val]? =
      some (addedRow before address link «until») := by
    simp only [hval]
    exact List.getElem?_set_self (by rw [hnb8]; exact hlt)
  rw [remember_neighbour_spec _ at1 hlt _ hget, Std.bind_ok]
  refine ⟨_, rfl, hval, ?_, rfl⟩
  change (core.cmp.impls.OrdUsize.max s.neighbours_used i).val = _
  rw [usize_max_val, hiv]
  rfl

theorem learn_yes_spec (s : ArrayLink) (addr : U32) (link : Std.Array U8 6#usize)
    (ordinary : fictionet_layer_link.Link.arp_group4 Mem s addr = ok false) (wf : CacheWF s)
    (hnot_held : ∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) :
    ∃ s', fictionet_layer_link.Link.learn Mem s addr link s.now .Yes = ok (false, s') ∧
      ((s' = s ∧ (∀ n ∈ s.neighbours.val, n.kept ≠ .Empty → n.address ≠ addr) ∧
        ∀ row ∈ s.neighbours.val, ¬ (row.kept = .Empty ∧ row.until = 0#u64) ∧
          ¬ ArpSlotReusable row s.now ∧ ¬ OldestFits row s.now .Peer) ∨
       (∃ idx : Usize, idx.val < 8 ∧ ∃ old before, s.neighbours.val[idx.val]? = some old ∧
          ((old.kept ≠ .Empty ∧ old.address = addr ∧ before = old) ∨
           ((∀ m ∈ s.neighbours.val, m.kept ≠ .Empty → m.address ≠ addr) ∧ before = NO_NEIGHBOUR ∧
            ((old.kept = .Empty ∧ old.until = 0#u64) ∨ ArpSlotReusable old s.now ∨
              OldestFits old s.now .Peer))) ∧
          s'.neighbours.val = s.neighbours.val.set idx.val (addedRow before addr link (heldUntil s)) ∧
          s'.neighbours_used.val = max s.neighbours_used.val (idx.val + 1) ∧
          s' = { s with
            neighbours := s'.neighbours
            neighbours_used := s'.neighbours_used
            neighbour_hint := ⟨idx, addr, link, heldUntil s⟩ })) := by
  unfold fictionet_layer_link.Link.learn
  simp only [ordinary, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, neighbours_len_eq]
  obtain ⟨idx, hidx, hidx_le, hidx_ok, hidx_prev⟩ := place_of_wf s addr wf
  rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok]
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  by_cases hlt8 : idx.val < 8
  · obtain ⟨n, hn_get, hne, haddr⟩ := hidx_ok hlt8
    have hlt : idx < 8#usize := by scalar_tac
    have hne8 : ¬ idx = 8#usize := fun h => by rw [h] at hlt8; simp at hlt8
    obtain ⟨s', hrun, hnb, hused, hs'⟩ := learn_tail_spec s addr link (heldUntil s) idx hlt8 n
    have hnh := decide_eq_false (hnot_held n (List.mem_of_getElem? hn_get) haddr)
    rw [hn_get]
    simp only [hnh, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    refine ⟨s', ?_, Or.inr ⟨idx, hlt8, n, n, hn_get, Or.inl ⟨hne, haddr, rfl⟩, hnb, hused, hs'⟩⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok]
    obtain ⟨n0, hn0, hn0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hlt8))
    have : n0 = n := by
      simp only [Array.val_to_slice] at hn0v
      rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hlt8)] at hn_get
      exact hn0v.trans (Option.some.inj hn_get)
    subst this
    rw [hn0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hne8), Std.bind_ok,
      ite_eq_right_of_eq_false _ _ (eq_false hne8)]
    simp only [lift, Std.bind_ok, mem_nb_mut] at hrun
    exact hrun
  · have hidx8 : idx.val = 8 := by omega
    have hidx8' : idx = 8#usize := UScalar.eq_of_val_eq hidx8
    have hnone : ∀ m ∈ s.neighbours.val, m.kept ≠ .Empty → m.address ≠ addr := by
      intro m hm hmk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
      exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) hmk
    have hnone' : s.neighbours.val[idx.val]? = none := List.getElem?_eq_none (by rw [hnb8]; omega)
    rw [hnone']
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hidx8']; decide)), Std.bind_ok,
      ite_eq_left_of_eq_true _ _ (eq_true hidx8')]
    obtain ⟨pf, hpf, hpfle, hpfok, hpfnone⟩ := place_for_spec s s.now .Peer
    rw [hpf, Std.bind_ok]
    by_cases hpf8 : pf = 8#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpf8)]
      have hpf8' : pf.val = 8 := by rw [hpf8]; rfl
      refine ⟨s, rfl, Or.inl ⟨rfl, hnone, fun row hrow => ?_⟩⟩
      obtain ⟨h1, h2, h3, -⟩ := hpfnone hpf8' row hrow
      exact ⟨h1, h2, h3⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpf8)]
      have hpflt : pf.val < 8 := by
        have : pf.val ≠ 8 := fun e => hpf8 (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨row, hrow, hcase⟩ := hpfok hpflt
      have hcase' : (row.kept = .Empty ∧ row.until = 0#u64) ∨ ArpSlotReusable row s.now ∨
          OldestFits row s.now .Peer := by
        rcases hcase with h | h | h | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · cases h
      obtain ⟨s', hrun, hnb, hused, hs'⟩ := learn_tail_spec s addr link (heldUntil s) pf hpflt NO_NEIGHBOUR
      simp only [lift, Std.bind_ok, mem_nb_mut] at hrun
      exact ⟨s', hrun, Or.inr ⟨pf, hpflt, row, NO_NEIGHBOUR, hrow, Or.inr ⟨hnone, rfl, hcase'⟩,
        hnb, hused, hs'⟩⟩

end LinkLayerArp
