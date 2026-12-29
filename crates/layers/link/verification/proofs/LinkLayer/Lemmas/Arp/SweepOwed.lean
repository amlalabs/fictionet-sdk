import LinkLayer.Effect.SweepOwed
import LinkLayer.Lemmas.Arp.Ring

/-! # What a pass over the frames owed leaves in the ring

`SweepOwed` on a link whose tables are arrays: the pass ends, takes frames off and
adds none, and keeps the link when no frame fails the test. When the test looks at
the frame alone, what is left is a filter of what was owed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The frames owed, first one first. -/
abbrev owedRing (s : lm.State) : List Owed := ringElems s.owed.val s.owed_start.val s.owed_len.val 8

theorem owedRing_length (s : lm.State) : (owedRing s).length = s.owed_len.val := by simp [ringElems]

variable {gone : lm.State → Owed → Result Bool} {s s' : lm.State} {k : Usize} {item : Owed}

/-- A frame is owed at every place before the count. -/
theorem owedAt_exists (start : s.owed_start.val < 8) (len : s.owed_len.val ≤ 8) (more : k < s.owed_len) :
    ∃ item, OwedAt lm.mem 8#usize s k item := by
  have inRing : k.val < s.owed_len.val := more
  have eight : (8#usize).val = 8 := rfl
  obtain ⟨place, ringAt, placeVal⟩ := ring_at_spec s.owed_start k 8#usize start (by omega)
  rw [eight] at placeVal
  obtain ⟨item, found, -⟩ := Library.ok_of_spec (Slice.index_usize_spec s.owed.to_slice place
    (by simp only [Slice.length, Array.val_to_slice, owed_len_8]; omega))
  exact ⟨item, more, place, _, ringAt, mem_owed_ref _, found⟩

theorem owedAt_eq (start : s.owed_start.val < 8) (len : s.owed_len.val ≤ 8)
    (at_ : OwedAt lm.mem 8#usize s k item) :
    item = s.owed.val.getD ((s.owed_start.val + k.val) % 8) NOTHING_OWED := by
  obtain ⟨more, place, ring, ringAt, read, found⟩ := at_
  have inRing : k.val < s.owed_len.val := more
  have eight : (8#usize).val = 8 := rfl
  obtain ⟨place', ringAt', placeVal⟩ := ring_at_spec s.owed_start k 8#usize start (by omega)
  obtain rfl := Library.ok_inj (ringAt.symm.trans ringAt')
  rw [eight] at placeVal
  rw [mem_owed_ref] at read
  obtain rfl := Library.ok_inj read
  obtain ⟨item', found', itemVal⟩ := Library.ok_of_spec (Slice.index_usize_spec s.owed.to_slice place
    (by simp only [Slice.length, Array.val_to_slice, owed_len_8]; omega))
  obtain rfl := Library.ok_inj (found.symm.trans found')
  simp only [Array.val_to_slice] at itemVal
  rw [itemVal, ← placeVal, LinkStationSend.getD_eq _ _ _ (by rw [owed_len_8]; omega)]

/-- The ring, split at the frame in place `k`. -/
theorem owedAt_split (start : s.owed_start.val < 8) (len : s.owed_len.val ≤ 8)
    (at_ : OwedAt lm.mem 8#usize s k item) :
    owedRing s = (owedRing s).take k.val ++ item :: (owedRing s).drop (k.val + 1) := by
  have inRing : k.val < s.owed_len.val := at_.here
  have get : (owedRing s)[k.val]'(by rw [owedRing_length]; exact inRing) = item := by
    simp only [owedRing, ringElems, List.getElem_map, List.getElem_range]
    exact (owedAt_eq start len at_).symm
  conv_lhs => rw [← List.take_append_drop k.val (owedRing s)]
  rw [List.drop_eq_getElem_cons (by rw [owedRing_length]; exact inRing), get]

/-- The bounds of the ring hold after the pass, and what is left was owed before, in the same order. -/
theorem sweep_sublist (sweep : SweepOwed lm.mem gone 8#usize s k s') :
    s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧ (owedRing s').Sublist (owedRing s) := by
  induction sweep with
  | past _ => exact fun start _ => ⟨start, le_refl _, .refl _⟩
  | keep _ _ _ _ ih => exact ih
  | @drop s popped s' k item taken at_ _ pop _ ih =>
    intro start len
    obtain ⟨_, _, post⟩ := pop_owed_spec s k start len at_.here
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (pop.symm.trans post.run)
    have fewer := post.owed_len_dec
    obtain ⟨start', len', sub⟩ := ih post.owed_start_lt (by omega)
    refine ⟨start', by omega, sub.trans ?_⟩
    change (ringElems popped.owed.val _ _ 8).Sublist (ringElems s.owed.val _ _ 8)
    rw [post.ring]
    conv_rhs => rw [post.split]
    exact (List.Sublist.refl _).append (List.sublist_cons_self _ _)

/-- The pass ends when the test always answers. -/
theorem sweep_total (answers : ∀ t item, ∃ goes, gone t item = ok goes) :
    ∀ (n : Nat) (s : lm.State) (k : Usize), s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      s.owed_len.val - k.val ≤ n → ∃ s', SweepOwed lm.mem gone 8#usize s k s' := by
  intro n
  induction n with
  | zero => exact fun s k _ _ left => ⟨s, .past (by scalar_tac)⟩
  | succ n ih =>
    intro s k start len left
    by_cases more : k < s.owed_len
    · have inRing : k.val < s.owed_len.val := more
      obtain ⟨item, at_⟩ := owedAt_exists start len more
      obtain ⟨goes, test⟩ := answers s item
      cases goes with
      | true =>
        obtain ⟨_, popped, post⟩ := pop_owed_spec s k start len inRing
        have fewer := post.owed_len_dec
        obtain ⟨s', rest⟩ := ih popped k post.owed_start_lt (by omega) (by omega)
        exact ⟨s', .drop at_ test post.run rest⟩
      | false =>
        obtain ⟨next, step, nextVal⟩ := Library.usize_add_ok k 1#usize (by scalar_tac)
        have one : (1#usize).val = 1 := rfl
        obtain ⟨s', rest⟩ := ih s next start len (by omega)
        exact ⟨s', .keep at_ test step rest⟩
    · exact ⟨s, .past more⟩

/-- When no frame owed fails the test, the link is as it was. -/
theorem sweep_none (sweep : SweepOwed lm.mem gone 8#usize s k s') :
    s.owed_start.val < 8 → s.owed_len.val ≤ 8 → (∀ item ∈ owedRing s, gone s item = ok false) → s' = s := by
  induction sweep with
  | past _ => exact fun _ _ _ => rfl
  | keep _ _ _ _ ih => exact ih
  | drop at_ goes _ _ _ =>
    intro start len none
    have member := owedAt_split start len at_ ▸ List.mem_append_right _ List.mem_cons_self
    exact absurd (Library.ok_inj (goes.symm.trans (none _ member))) (by decide)

/-- A pass whose test looks at the frame alone filters the places from `k` on. -/
theorem sweep_filter {goes : Owed → Bool} (sweep : SweepOwed lm.mem (fun _ item => ok (goes item)) 8#usize s k s') :
    s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      owedRing s' = (owedRing s).take k.val ++ ((owedRing s).drop k.val).filter fun item => !goes item := by
  induction sweep with
  | @past s k last =>
    intro _ _
    have all : (owedRing s).length ≤ k.val := by rw [owedRing_length]; scalar_tac
    rw [List.take_of_length_le all, List.drop_eq_nil_of_le all, List.filter_nil, List.append_nil]
  | @keep s s' k next item at_ stays step _ ih =>
    intro start len
    have nextVal := Library.add_val step
    have one : (1#usize).val = 1 := rfl
    have split := owedAt_split start len at_
    have inRing : k.val < (owedRing s).length := by rw [owedRing_length]; exact at_.here
    have taken : ((owedRing s).take k.val).length = k.val := by rw [List.length_take]; omega
    have after : (owedRing s).drop k.val = item :: (owedRing s).drop (k.val + 1) := by
      conv_lhs => rw [split, List.drop_append, taken, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    have before : (owedRing s).take (k.val + 1) = (owedRing s).take k.val ++ [item] := by
      rw [List.take_add_one, ← List.head?_drop, after]; rfl
    rw [ih start len, nextVal, one, before, after, List.filter_cons, Library.ok_inj stays]
    simp
  | @drop s popped s' k item taken at_ goes pop _ ih =>
    intro start len
    obtain ⟨_, _, post⟩ := pop_owed_spec s k start len at_.here
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (pop.symm.trans post.run)
    have fewer := post.owed_len_dec
    have split := owedAt_split start len at_
    have inRing : k.val < (owedRing s).length := by rw [owedRing_length]; exact at_.here
    have length : ((owedRing s).take k.val).length = k.val := by rw [List.length_take]; omega
    have after : (owedRing s).drop k.val = item :: (owedRing s).drop (k.val + 1) := by
      conv_lhs => rw [split, List.drop_append, length, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    have ring : owedRing popped = (owedRing s).take k.val ++ (owedRing s).drop (k.val + 1) := post.ring
    rw [ih post.owed_start_lt (by omega), ring, List.take_append_of_le_length (by omega), List.take_take,
      Nat.min_self, List.drop_append, length, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega), List.nil_append, after, List.filter_cons, Library.ok_inj goes]
    simp

/-- The slice the pass reads has eight places. -/
theorem owed_slice_len (s : lm.State) : s.owed.to_slice.len = 8#usize :=
  UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice])

end LinkLayerArp
