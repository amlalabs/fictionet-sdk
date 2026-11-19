import DnsEngineRust.Loops

/-! # Stable slots

A `Slots` list keeps its rows in place and its list order in `order`: the
first `count` entries name the live slots in list order (`liveSlots`), the
rest the free ones. `live` reads the rows through the order. `SlotsOk`
says the order is a permutation of the slot numbers, so live and free slots
are distinct. Every theorem is about the Aeneas translation of
`engines/dns/src/slots.rs`, for every input. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {T : Type} {N : Usize}

/-- The live slot numbers, in list order. -/
def liveSlots (sl : slots.Slots T N) : List U16 := sl.order.val.take sl.count.val

/-- The live rows, in list order. -/
def live (sl : slots.Slots T N) : List T :=
  (liveSlots sl).filterMap fun i => sl.rows.val[i.val]?

/-- The order names every slot once, and the count is within the table. -/
structure SlotsOk (sl : slots.Slots T N) : Prop where
  count : sl.count.val ≤ N.val
  nodup : sl.order.val.Nodup
  bound : ∀ i ∈ sl.order.val, i.val < N.val

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem filterMap_drop_of_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → ∀ k, (l.filterMap f).drop k = (l.drop k).filterMap f := by
  intro l
  induction l with
  | nil => intro _ k; simp
  | cons x xs ih =>
    intro hs k
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hs x List.mem_cons_self)
    rw [List.filterMap_cons_some hy]
    cases k with
    | zero => simp [List.filterMap_cons_some hy]
    | succ k =>
      simp only [List.drop_succ_cons]
      exact ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) k

theorem length_filterMap_of_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → (l.filterMap f).length = l.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
    intro hs
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hs x List.mem_cons_self)
    rw [List.filterMap_cons_some hy, List.length_cons, List.length_cons,
      ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))]

theorem filterMap_eraseIdx_of_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → ∀ k,
      (l.eraseIdx k).filterMap f = (l.filterMap f).eraseIdx k := by
  intro l
  induction l with
  | nil => intro _ k; simp
  | cons x xs ih =>
    intro hs k
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hs x List.mem_cons_self)
    rw [List.filterMap_cons_some hy]
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.eraseIdx_cons_succ, List.filterMap_cons_some hy]
      rw [ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) k]

namespace SlotsOk

variable {sl : slots.Slots T N}

theorem liveSlots_length (h : SlotsOk sl) : (liveSlots sl).length = sl.count.val := by
  simp only [liveSlots, List.length_take, array_length]; have := h.count; omega

theorem mem_bound (h : SlotsOk sl) {i : U16} (hi : i ∈ liveSlots sl) : i.val < N.val :=
  h.bound i (List.mem_of_mem_take hi)

theorem some_row (h : SlotsOk sl) : ∀ i ∈ liveSlots sl, (sl.rows.val[i.val]?).isSome := by
  intro i hi
  have := h.mem_bound hi
  simp [array_length, this]

theorem live_length (h : SlotsOk sl) : (live sl).length = sl.count.val := by
  rw [live, length_filterMap_of_some _ _ h.some_row, h.liveSlots_length]

theorem liveSlots_nodup (h : SlotsOk sl) : (liveSlots sl).Nodup :=
  h.nodup.sublist (List.take_sublist _ _)

/-- The entry at position `at` and the ones after it. -/
theorem live_drop (h : SlotsOk sl) (at' : Nat) (hat : at' < sl.count.val) :
    ∃ (hN : (sl.order.val[at']'(by rw [array_length]; have := h.count; omega)).val < N.val),
      (live sl).drop at' =
        sl.rows.val[(sl.order.val[at']'(by rw [array_length]; have := h.count; omega)).val]'(by
          have := array_length sl.rows; omega) :: (live sl).drop (at' + 1) := by
  have hl : at' < (liveSlots sl).length := by rw [h.liveSlots_length]; exact hat
  have hget : (liveSlots sl)[at'] = sl.order.val[at']'(by rw [array_length]; have := h.count; omega) := by
    simp [liveSlots]
  have hN := h.mem_bound (List.getElem_mem hl)
  rw [hget] at hN
  refine ⟨hN, ?_⟩
  unfold live
  rw [filterMap_drop_of_some _ _ h.some_row, filterMap_drop_of_some _ _ h.some_row,
    List.drop_eq_getElem_cons hl, hget, List.filterMap_cons_some]
  simp [array_length, hN]

end SlotsOk

/-- Rows that change only by `f` on live slots, under the same order, give
the live rows mapped by `f`. -/
theorem live_congr {sl sl' : slots.Slots T N} (f : T → T)
    (ho : liveSlots sl' = liveSlots sl)
    (hr : ∀ i ∈ liveSlots sl, sl'.rows.val[i.val]? = (sl.rows.val[i.val]?).map f) :
    live sl' = (live sl).map f := by
  unfold live
  rw [ho, List.map_filterMap]
  apply List.filterMap_congr
  intro i hi
  rw [hr i hi]

/-- A row written at a free slot leaves the live rows as they were. -/
theorem live_set_free {sl : slots.Slots T N} (j : Usize) (x : T)
    (hj : ∀ i ∈ liveSlots sl, i.val ≠ j.val) :
    live { sl with rows := sl.rows.set j x } = live sl := by
  have := live_congr (sl := sl) (sl' := { sl with rows := sl.rows.set j x }) id rfl (by
    intro i hi
    simp only [Array.set_val_eq, Option.map_id_fun, id_eq]
    rw [List.getElem?_set_ne (fun e => hj i hi e.symm)])
  simpa using this

/-! ## `slot`, `free`, `take_free` -/

theorem cast_u16_usize (i : U16) : (UScalar.cast .Usize i).val = i.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : i.val < 2 ^ 16 := by scalar_tac
  have : 2 ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide)
    (by cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
  omega

theorem slot_spec (copy : core.marker.Copy T) (sl : slots.Slots T N) (h : SlotsOk sl)
    (at' : Usize) (hat : at'.val < sl.count.val) :
    ∃ i : Usize, slots.Slots.slot copy sl at' = ok i ∧
      i.val = (sl.order.val[at'.val]'(by rw [array_length]; have := h.count; omega)).val := by
  have hN : at'.val < N.val := by have := h.count; omega
  have hN' : at' < N := by scalar_tac
  refine ⟨UScalar.cast .Usize (sl.order.val[at'.val]'(by rw [array_length]; exact hN)), ?_, cast_u16_usize _⟩
  simp [slots.Slots.slot, hN', index_ok _ _ hN]

theorem free_spec (copy : core.marker.Copy T) (sl : slots.Slots T N) (h : SlotsOk sl)
    (hc : sl.count.val < N.val) :
    ∃ j : Usize, slots.Slots.free copy sl = ok j ∧
      j.val = (sl.order.val[sl.count.val]'(by rw [array_length]; exact hc)).val ∧
      j.val < N.val ∧ ∀ i ∈ liveSlots sl, i.val ≠ j.val := by
  have hc' : sl.count < N := by scalar_tac
  have hmem : sl.order.val[sl.count.val]'(by rw [array_length]; exact hc) ∈ sl.order.val :=
    List.getElem_mem _
  refine ⟨UScalar.cast .Usize (sl.order.val[sl.count.val]'(by rw [array_length]; exact hc)), ?_,
    cast_u16_usize _, by rw [cast_u16_usize]; exact h.bound _ hmem, ?_⟩
  · simp [slots.Slots.free, hc', index_ok _ _ hc]
  · intro i hi he
    rw [cast_u16_usize] at he
    have hie : i = sl.order.val[sl.count.val]'(by rw [array_length]; exact hc) :=
      UScalar.eq_of_val_eq he
    obtain ⟨k, hk, hik⟩ := List.getElem_of_mem hi
    have hkc : k < sl.count.val := by
      have := hk; simp only [liveSlots, List.length_take, array_length] at this; omega
    have hk' : k < sl.order.val.length := by rw [array_length]; omega
    have : sl.order.val[k] = sl.order.val[sl.count.val]'(by rw [array_length]; exact hc) := by
      rw [← hie, ← hik]; simp [liveSlots]
    have := (List.Nodup.getElem_inj_iff h.nodup).mp this
    omega

/-- Writing the free slot's row and appending it adds the row last. -/
theorem take_free_spec (copy : core.marker.Copy T) (sl : slots.Slots T N) (h : SlotsOk sl)
    (hc : sl.count.val < N.val) (j : Usize)
    (hj : j.val = (sl.order.val[sl.count.val]'(by rw [array_length]; exact hc)).val) (x : T) :
    ∃ sl', slots.Slots.take_free copy { sl with rows := sl.rows.set j x } = ok sl' ∧
      SlotsOk sl' ∧ sl'.count.val = sl.count.val + 1 ∧
      liveSlots sl' = liveSlots sl ++ [sl.order.val[sl.count.val]'(by rw [array_length]; exact hc)] ∧
      live sl' = live sl ++ [x] ∧
      (∀ i ∈ liveSlots sl, sl'.rows.val[i.val]? = sl.rows.val[i.val]?) := by
  have hc' : sl.count < N := by scalar_tac
  obtain ⟨c1, hadd, hv⟩ := add_one_ok sl.count (by scalar_tac)
  have hjN : j.val < N.val := by rw [hj]; exact h.bound _ (List.getElem_mem _)
  have hlive : liveSlots { sl with rows := sl.rows.set j x, count := c1 } =
      liveSlots sl ++ [sl.order.val[sl.count.val]'(by rw [array_length]; exact hc)] := by
    simp only [liveSlots, hv]
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [array_length]; exact hc)]
    rfl
  have hfree : ∀ i ∈ liveSlots sl, i.val ≠ j.val := by
    obtain ⟨j', run, hv', _, hne⟩ := free_spec copy sl h hc
    intro i hi; rw [hj, ← hv']; exact hne i hi
  refine ⟨{ sl with rows := sl.rows.set j x, count := c1 }, ?_, ⟨by simp only; omega, h.nodup, h.bound⟩,
    hv, hlive, ?_, ?_⟩
  · simp [slots.Slots.take_free, hc', hadd]
  · unfold live
    rw [hlive, List.filterMap_append]
    have hsame := live_set_free j x hfree
    unfold live at hsame
    simp only at hsame
    rw [show (liveSlots { sl with rows := sl.rows.set j x }) = liveSlots sl from rfl] at hsame
    rw [hsame]
    congr 1
    simp only [Array.set_val_eq, List.filterMap_cons, List.filterMap_nil]
    rw [← hj, List.getElem?_set_self (by rw [array_length]; exact hjN)]
  · intro i hi
    simp only [Array.set_val_eq]
    rw [List.getElem?_set_ne (fun e => hfree i hi e.symm)]

/-! ## `find` and `any` -/

theorem find_loop_spec {K : Type} (inst : table.Test K T) (test : K) (p : T → Bool)
    (hp : ∀ x, inst.test test x = ok (p x)) (sl : slots.Slots T N) (h : SlotsOk sl) :
    ∀ (n : Nat) (at' : Usize), sl.count.val - at'.val = n → at'.val ≤ sl.count.val →
      ∃ r : Usize, slots.Slots.find_loop inst sl test at' = ok r ∧
        r.val = at'.val + ((live sl).drop at'.val).findIdx p := by
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    have hnot : ¬ at' < sl.count := by scalar_tac
    refine ⟨sl.count, by rw [slots.Slots.find_loop]; simp [hnot], ?_⟩
    have : (live sl).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; rw [h.live_length]; omega
    rw [this]; simp; omega
  | succ n ih =>
    intro at' hn hle
    have hlt : at' < sl.count := by scalar_tac
    have hltv : at'.val < sl.count.val := by omega
    have hNv : at'.val < N.val := by have := h.count; omega
    have hN : at' < N := by scalar_tac
    obtain ⟨hs, hdrop⟩ := h.live_drop at'.val hltv
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    obtain ⟨i, hi⟩ : ∃ i, i = sl.order.val[at'.val]'(by rw [array_length]; exact hNv) := ⟨_, rfl⟩
    have hs' : i.val < N.val := by rw [hi]; exact hs
    have hcast : (UScalar.cast .Usize i).val = i.val := cast_u16_usize i
    have hsN : UScalar.cast .Usize i < N := by scalar_tac
    have hsNv : (UScalar.cast .Usize i).val < N.val := by rw [hcast]; exact hs'
    have hrow : sl.rows.val[(UScalar.cast .Usize i).val]'(by rw [array_length]; exact hsNv) =
        sl.rows.val[i.val]'(by rw [array_length]; exact hs') := by simp only [hcast]
    have hidx : Array.index_usize sl.order at' = ok i := by rw [index_ok _ _ hNv, hi]
    rw [slots.Slots.find_loop]
    simp only [hlt, hN, ↓reduceIte, hidx, bind_ok, lift, hsN, index_ok _ _ hsNv, hp, hrow]
    have hdrop' : (live sl).drop at'.val =
        sl.rows.val[i.val]'(by rw [array_length]; exact hs') :: (live sl).drop (at'.val + 1) := by
      rw [hdrop]; congr 1; simp only [hi]
    rw [hdrop', List.findIdx_cons]
    cases hpx : p (sl.rows.val[i.val]'(by rw [array_length]; exact hs')) with
    | true => exact ⟨at', by simp, by simp⟩
    | false =>
      obtain ⟨r, run, hr⟩ := ih at1 (by omega) (by omega)
      refine ⟨r, by simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok]; exact run, ?_⟩
      rw [hr, hv]; simp; omega

/-- `find` is the position of the first live row the test picks, or the
count. -/
theorem find_spec {K : Type} (copy : core.marker.Copy T) (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (sl : slots.Slots T N)
    (h : SlotsOk sl) :
    ∃ r : Usize, slots.Slots.find copy inst sl test = ok r ∧ r.val = (live sl).findIdx p := by
  obtain ⟨r, run, hr⟩ := find_loop_spec inst test p hp sl h (sl.count.val - 0) 0#usize (by simp) (by simp)
  exact ⟨r, run, by simpa using hr⟩

theorem any_slots_spec {K : Type} (copy : core.marker.Copy T) (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (sl : slots.Slots T N)
    (h : SlotsOk sl) :
    slots.Slots.any copy inst sl test = ok ((live sl).any p) := by
  obtain ⟨r, run, hr⟩ := find_spec copy inst test p hp sl h
  unfold slots.Slots.any
  rw [run]
  simp only [bind_ok]
  congr 1
  have hlen := h.live_length
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  have : r < sl.count ↔ r.val < sl.count.val := by scalar_tac
  rw [this, hr, ← hlen, List.findIdx_lt_length, List.any_eq_true]

/-! ## `remove_at` -/

theorem shift_up_loop_spec (order : Array U16 N) (count from' : Usize) (hc : count.val ≤ N.val)
    (hf : 0 < from'.val) :
    ∀ (n : Nat) (arr : Array U16 N) (k : Usize), count.val - k.val = n → from'.val ≤ k.val →
      (∀ j, arr.val[j]? =
        if from'.val - 1 ≤ j ∧ j + 1 < k.val then order.val[j + 1]? else order.val[j]?) →
      ∃ arr', slots.shift_up_loop arr count k = ok arr' ∧
        ∀ j, arr'.val[j]? =
          if from'.val - 1 ≤ j ∧ j + 1 < max k.val count.val then order.val[j + 1]?
          else order.val[j]? := by
  intro n
  induction n with
  | zero =>
    intro arr k hn hk harr
    have hnot : ¬ k < count := by scalar_tac
    refine ⟨arr, by rw [slots.shift_up_loop]; simp [hnot], ?_⟩
    intro j
    rw [harr j]
    have : max k.val count.val = k.val := by omega
    rw [this]
  | succ n ih =>
    intro arr k hn hk harr
    have hlt : k < count := by scalar_tac
    have hkN : k.val < N.val := by omega
    have hkN' : k < N := by scalar_tac
    have hpos : k > 0#usize := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    obtain ⟨km, hsub, hkm⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hkm' : km.val = k.val - 1 := by simp at hkm; omega
    have hkmN : km.val < N.val := by omega
    have hk : arr.val[k.val]? = order.val[k.val]? := by
      rw [harr k.val, ite_f (by omega)]
    let arr1 := arr.set km (arr.val[k.val]'(by rw [array_length]; exact hkN))
    obtain ⟨arr', run, hres⟩ := ih arr1 k1 (by omega) (by omega) (by
      intro j
      simp only [arr1, Array.set_val_eq, List.getElem?_set, array_length]
      by_cases hjk : km.val = j
      · rw [ite_t hjk, ite_t (by omega), ite_t (by omega), ← hjk, hkm',
          show k.val - 1 + 1 = k.val by omega, ← hk, List.getElem?_eq_getElem]
      · rw [ite_f hjk, harr j]
        by_cases hc1 : from'.val - 1 ≤ j ∧ j + 1 < k.val
        · rw [ite_t hc1, ite_t (by omega)]
        · rw [ite_f hc1, ite_f (by omega)])
    refine ⟨arr', ?_, ?_⟩
    · rw [slots.shift_up_loop]
      simp only [hlt, hkN', hpos, ↓reduceIte, index_ok _ _ hkN, hsub, bind_ok,
        update_ok _ _ _ hkmN, hadd]
      exact run
    · intro j
      rw [hres j]
      have : max k1.val count.val = max k.val count.val := by omega
      rw [this]

theorem remove_at_spec (copy : core.marker.Copy T) (sl : slots.Slots T N) (h : SlotsOk sl)
    (at' : Usize) (hat : at'.val < sl.count.val) :
    ∃ sl', slots.Slots.remove_at copy sl at' = ok sl' ∧ SlotsOk sl' ∧ sl'.rows = sl.rows ∧
      sl'.count.val = sl.count.val - 1 ∧
      liveSlots sl' = (liveSlots sl).eraseIdx at'.val ∧
      live sl' = (live sl).eraseIdx at'.val := by
  have hcN := h.count
  have hnot : ¬ at' >= sl.count := by scalar_tac
  have hnot2 : ¬ sl.count > N := by scalar_tac
  have hatN : at'.val < N.val := by omega
  obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
  obtain ⟨arr, run, harr⟩ := shift_up_loop_spec sl.order sl.count at1 hcN (by omega)
    (sl.count.val - at1.val) sl.order at1 rfl (le_refl _) (by
      intro j
      have : ¬ (at1.val - 1 ≤ j ∧ j + 1 < at1.val) := by omega
      rw [ite_f this])
  obtain ⟨c1, hsub, hc1⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := sl.count) (y := 1#usize) (by scalar_tac))
  have hc1' : c1.val = sl.count.val - 1 := by simp at hc1; omega
  have hc1N : c1.val < N.val := by omega
  obtain ⟨o, ho⟩ : ∃ o, o = sl.order.val := ⟨_, rfl⟩
  have hoN : o.length = N.val := by rw [ho, array_length]
  obtain ⟨x, hx⟩ : ∃ x, x = sl.order.val[at'.val]'(by rw [array_length]; exact hatN) := ⟨_, rfl⟩
  have hxo : o[at'.val]? = some x := by rw [ho, hx, List.getElem?_eq_getElem]
  let ord := arr.set c1 x
  have hmax : max at1.val sl.count.val = sl.count.val := by omega
  -- The new order as a list: the live slots without `at`, then `x`, then the free ones.
  have hordList : ord.val = (o.take sl.count.val).eraseIdx at'.val ++ [x] ++ o.drop sl.count.val := by
    have hlen1 : ((o.take sl.count.val).eraseIdx at'.val).length = sl.count.val - 1 := by
      rw [List.length_eraseIdx_of_lt (by simp [hoN]; omega), List.length_take, hoN]; omega
    apply List.ext_getElem?
    intro j
    simp only [ord, Array.set_val_eq, List.getElem?_set, array_length]
    rw [harr j, hmax, ← ho]
    by_cases hj1 : j + 1 < sl.count.val
    · rw [ite_f (by omega), List.append_assoc, List.getElem?_append_left (by omega),
        List.getElem?_eraseIdx]
      by_cases ha : j < at'.val
      · rw [ite_f (by omega), ite_t ha, List.getElem?_take, ite_t (by omega)]
      · rw [ite_t (by omega), ite_f ha, List.getElem?_take, ite_t (by omega)]
    · by_cases hje : j + 1 = sl.count.val
      · rw [ite_t (by omega), ite_t (by omega), List.append_assoc,
          List.getElem?_append_right (by omega), hlen1, show j - (sl.count.val - 1) = 0 by omega]
        rfl
      · rw [ite_f (by omega), ite_f (by omega), List.append_assoc,
          List.getElem?_append_right (by omega), hlen1, List.getElem?_append_right (by simp; omega),
          List.getElem?_drop]
        simp only [List.length_singleton]
        congr 1; omega
  have hlt : at'.val < (o.take sl.count.val).length := by simp [hoN]; omega
  have hperm : ord.val.Perm o := by
    rw [hordList]
    have hsplit : o = o.take sl.count.val ++ o.drop sl.count.val := (List.take_append_drop _ _).symm
    have hx' : (o.take sl.count.val)[at'.val]'hlt = x := by
      have h1 : (o.take sl.count.val)[at'.val]? = some x := by
        rw [List.getElem?_take, ite_t hat, hxo]
      rw [List.getElem?_eq_getElem hlt] at h1
      exact Option.some.inj h1
    have hmid : o.take sl.count.val = (o.take sl.count.val).take at'.val ++
        x :: (o.take sl.count.val).drop (at'.val + 1) := by
      rw [← hx', ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
    have hins : ((o.take sl.count.val).eraseIdx at'.val ++ [x]).Perm (o.take sl.count.val) := by
      rw [List.eraseIdx_eq_take_drop_succ]
      conv => rhs; rw [hmid]
      exact (List.perm_append_singleton _ _).trans List.perm_middle.symm
    conv => rhs; rw [hsplit]
    exact hins.append_right _
  have hls : liveSlots { sl with order := ord, count := c1 } = (liveSlots sl).eraseIdx at'.val := by
    simp only [liveSlots, hordList, hc1', ← ho]
    have hlen : ((o.take sl.count.val).eraseIdx at'.val).length = sl.count.val - 1 := by
      rw [List.length_eraseIdx_of_lt (by simp [hoN]; omega), List.length_take, hoN]; omega
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  refine ⟨{ sl with order := ord, count := c1 }, ?_, ⟨by simp only; omega, ?_, ?_⟩, rfl, hc1', hls, ?_⟩
  · unfold slots.Slots.remove_at slots.shift_up
    simp only [hnot, hnot2, ↓reduceIte, index_ok _ _ hatN, bind_ok, hadd, run, hsub,
      update_ok _ _ _ hc1N, ord, hx]
  · exact hperm.nodup_iff.mpr (by rw [ho]; exact h.nodup)
  · intro i hi; exact h.bound i (by rw [← ho]; exact hperm.subset hi)
  · unfold live
    rw [hls]
    exact filterMap_eraseIdx_of_some _ _ h.some_row _

/-! ## `new` -/

/-- A new slot list is empty, with every slot free in slot order. -/
theorem new_spec (copy : core.marker.Copy T) (empty : T) (hN : N.val ≤ 65536) :
    ∃ sl, slots.Slots.new N copy empty = ok sl ∧ SlotsOk sl ∧ sl.count.val = 0 ∧ live sl = [] := by
  have hs := core.array.from_fn.spec N
    (slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16 N copy) ()
    (fun _ _ => True) (fun j (v : U16) => v.val = j) trivial (by
      intro i g hi _
      simp only [slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16,
        slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16.call_mut, lift, bind_ok,
        and_true]
      simp only [WP.spec_ok]
      show (UScalar.cast .U16 i).val = i.val
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      simp [UScalarTy.numBits]
      omega)
  obtain ⟨a, ha, hav⟩ := TableProofs.ok_of_spec hs
  have hlen : a.val.length = N.val := array_length a
  refine ⟨{ rows := Array.repeat N empty, order := a, count := 0#usize }, ?_, ⟨by simp, ?_, ?_⟩, rfl, ?_⟩
  · simp [slots.Slots.new, ha]
  · rw [List.nodup_iff_injective_get]
    intro x y hxy
    apply Fin.ext
    have hx := hav x.val x.isLt
    have hy := hav y.val y.isLt
    simp only [List.get_eq_getElem] at hxy
    rw [← hx, ← hy, hxy]
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    rw [hav j hj]
    exact hlen ▸ hj
  · simp [live, liveSlots]

end DnsEngineRust
