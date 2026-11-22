import Charsets
import Library
import FictionetProtoCharsets

/-!
# The translated repertoire checks meet `Charsets.Repertoire`

`repertoire::in_ranges`, the binary search over a table of closed ranges, answers
`Charsets.Ranges.Mem` on every table whose ranges are nonempty and ascend with a gap
between neighbours. The two tables of the crate are `Charsets.Data.assigned40` and
`Charsets.Data.assigned30`, so `is_ucs`, `is_bmp`, `is_ucs_2000` and `is_bmp_2000`
answer the repertoires of ISO/IEC 10646:2003 and 10646-1:2000. Each of the other checks
answers its rule of X.680 41 or ISO/IEC 10646.
-/

open Aeneas Aeneas.Std Result fictionet_proto_charsets

namespace CharsetsRepertoire

/-- The ranges of a translated table, as numbers. -/
def rows (table : Slice (U32 × U32)) : List (Nat × Nat) :=
  table.val.map fun p => (p.1.val, p.2.val)

theorem contains_iff (L : List (Nat × Nat)) (c : Nat) :
    L.contains c = true ↔ ∃ j, ∃ h : j < L.length, L[j].1 ≤ c ∧ c ≤ L[j].2 := by
  unfold Charsets.Ranges.contains
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hc⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨j, hj, hc⟩
  · rintro ⟨j, hj, hc⟩
    exact ⟨L[j], List.getElem_mem hj, by simpa using hc⟩

theorem rows_length (table : Slice (U32 × U32)) : (rows table).length = table.val.length := by
  simp [rows]

theorem index_eq (table : Slice (U32 × U32)) (m : Usize) (hm : m.val < table.val.length) :
    ∃ p : U32 × U32, Slice.index_usize table m = ok p ∧
      p.1.val = ((rows table)[m.val]'(by rw [rows_length]; exact hm)).1 ∧
      p.2.val = ((rows table)[m.val]'(by rw [rows_length]; exact hm)).2 := by
  refine ⟨table.val[m.val], ?_, ?_, ?_⟩
  · simp [Slice.index_usize, List.getElem?_eq_getElem hm]
  · simp [rows]
  · simp [rows]

/-- The search between `low` and `high`, all ranges below `low` ending before `code`
and all from `high` on starting after it. -/
theorem loop_spec (table : Slice (U32 × U32)) (code : U32)
    (hok : ∀ i (h : i < (rows table).length), (rows table)[i].1 ≤ (rows table)[i].2)
    (hsorted : ∀ i j (hij : i < j) (hj : j < (rows table).length),
      (rows table)[i].2 < (rows table)[j].1) :
    ∀ (n : Nat) (low high : Usize), high.val - low.val = n →
    low.val ≤ high.val → high.val ≤ table.val.length →
    (∀ j (h : j < (rows table).length), j < low.val → (rows table)[j].2 < code.val) →
    (∀ j (h : j < (rows table).length), high.val ≤ j → code.val < (rows table)[j].1) →
    repertoire.in_ranges_loop table code low high = ok ((rows table).contains code.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro low high hn hlh hh hlo hhi
    rw [repertoire.in_ranges_loop]
    by_cases hlt : low < high
    · have hlt' : low.val < high.val := by scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.sub_spec (x := high) (y := low) (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.div_spec i (y := 2#usize) (by simp))
      obtain ⟨m, hm, hmv⟩ := Library.ok_of_spec (Usize.add_spec (x := low) (y := i1) (by scalar_tac))
      simp only [hi, hi1, hm, bind_tc_ok, bind_ok]
      have hmv' : m.val = low.val + (high.val - low.val) / 2 := by
        rw [hmv, hi1v, hiv.1]; try simp
      have hmlen : m.val < table.val.length := by omega
      obtain ⟨⟨f, l⟩, hp, hp1, hp2⟩ := index_eq table m hmlen
      simp only [hp, bind_tc_ok, bind_ok]
      change (if code < f then _ else _) = _
      have hmL : m.val < (rows table).length := by rw [rows_length]; exact hmlen
      have hf : f.val = ((rows table)[m.val]'hmL).1 := hp1
      have hl : l.val = ((rows table)[m.val]'hmL).2 := hp2
      by_cases h1 : code < f
      · simp only [h1, ↓reduceIte]
        refine ih (m.val - low.val) (by omega) low m rfl (by omega) (by omega) hlo ?_
        intro j hj hjm
        have h1' : code.val < f.val := by scalar_tac
        rcases Nat.eq_or_lt_of_le hjm with rfl | hjm'
        · rw [← hf]; exact h1'
        · have := hsorted m.val j hjm' hj
          have := hok m.val hmL
          omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : code > l
        · simp only [h2, ↓reduceIte]
          obtain ⟨m1, hm1, hm1v⟩ := Library.ok_of_spec (Usize.add_spec (x := m) (y := 1#usize)
            (by scalar_tac))
          simp only [hm1, bind_tc_ok, bind_ok]
          have hm1v' : m1.val = m.val + 1 := by rw [hm1v]; try simp
          refine ih (high.val - m1.val) (by omega) m1 high rfl (by omega) hh ?_ hhi
          intro j hj hjm
          have h2' : l.val < code.val := by scalar_tac
          rcases Nat.lt_or_ge j m.val with hjm' | hjm'
          · have := hsorted j m.val hjm' hmL
            have := hok j hj
            have := hok m.val hmL
            omega
          · have : j = m.val := by omega
            subst this
            rw [← hl]; exact h2'
        · simp only [h2, ↓reduceIte]
          have h1' : f.val ≤ code.val := by scalar_tac
          have h2' : code.val ≤ l.val := by scalar_tac
          have : (rows table).contains code.val = true :=
            (contains_iff _ code.val).2 ⟨m.val, hmL, by rw [← hf]; exact h1',
              by rw [← hl]; exact h2'⟩
          rw [this]
    · simp only [hlt, ↓reduceIte]
      have : (rows table).contains code.val = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨j, hj, h1, h2⟩ := (contains_iff _ code.val).1 h
        rcases Nat.lt_or_ge j low.val with hjl | hjl
        · have := hlo j hj hjl; omega
        · have := hhi j hj (by scalar_tac); omega
      rw [this]

/-- The search answers membership in the table, for every table of nonempty ranges
ascending with a gap between neighbours. -/
theorem in_ranges_spec (table : Slice (U32 × U32)) (code : U32)
    (hok : ∀ i (h : i < (rows table).length), (rows table)[i].1 ≤ (rows table)[i].2)
    (hsorted : ∀ i j (hij : i < j) (hj : j < (rows table).length),
      (rows table)[i].2 < (rows table)[j].1) :
    repertoire.in_ranges table code = ok (decide (Charsets.Ranges.Mem (rows table) code.val)) := by
  unfold repertoire.in_ranges
  rw [loop_spec table code hok hsorted _ 0#usize (Slice.len table) rfl (by simp) (by simp)
    (fun j _ h => by simp at h) (fun j hj h => by rw [rows_length] at hj; scalar_tac)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [Charsets.Ranges.contains_iff, decide_eq_true_eq]

/-- Ranges in ascending order, each nonempty, with a gap between neighbours. -/
def sortedB : List (Nat × Nat) → Bool
  | a :: b :: t => decide (a.1 ≤ a.2) && decide (a.2 < b.1) && sortedB (b :: t)
  | [a] => decide (a.1 ≤ a.2)
  | [] => true

theorem sorted_ok : ∀ (L : List (Nat × Nat)), sortedB L = true →
    ∀ (i : Nat) (h : i < L.length), L[i].1 ≤ L[i].2
  | [], _, i, h => by simp at h
  | [a], hs, i, h => by
    simp at h; subst h; simpa [sortedB] using hs
  | a :: b :: t, hs, i, h => by
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at hs
    cases i with
    | zero => exact hs.1.1
    | succ i => exact sorted_ok (b :: t) hs.2 i (by simp at h ⊢; omega)

theorem sorted_lt : ∀ (L : List (Nat × Nat)), sortedB L = true →
    ∀ (i j : Nat) (hij : i < j) (hj : j < L.length), L[i].2 < L[j].1
  | [], _, i, j, _, hj => by simp at hj
  | [a], _, i, j, hij, hj => by simp at hj; omega
  | a :: b :: t, hs, i, j, hij, hj => by
    have hs' := hs
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at hs'
    obtain ⟨⟨_, hab⟩, ht⟩ := hs'
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        cases j with
        | zero => simpa using hab
        | succ j =>
          have := sorted_lt (b :: t) ht 0 (j + 1) (by omega) (by simp at hj ⊢; omega)
          have hb := sorted_ok (b :: t) ht 0 (by simp)
          simp only [List.getElem_cons_zero] at this hb
          omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact sorted_lt (b :: t) ht i j (by omega) (by simp at hj ⊢; omega)

/-! ## The two tables -/

theorem table_2003 :
    rows (Array.to_slice repertoire.ASSIGNED_2003) = Charsets.Data.assigned40 := by
  unfold rows repertoire.ASSIGNED_2003
  decide +kernel

theorem table_2000 :
    rows (Array.to_slice repertoire.ASSIGNED_2000) = Charsets.Data.assigned30 := by
  unfold rows repertoire.ASSIGNED_2000
  decide +kernel

theorem sorted_2003 : sortedB Charsets.Data.assigned40 = true := by decide +kernel

theorem sorted_2000 : sortedB Charsets.Data.assigned30 = true := by decide +kernel

/-- A search over a table equal to a sorted spec table answers that table. -/
theorem search_table (table : Slice (U32 × U32)) (L : Charsets.Ranges) (hL : rows table = L)
    (hs : sortedB L = true) (code : U32) :
    repertoire.in_ranges table code = ok (decide (L.Mem code.val)) := by
  rw [in_ranges_spec table code (by rw [hL]; exact sorted_ok L hs)
    (by rw [hL]; exact sorted_lt L hs), hL]

/-! ## Each check -/

theorem is_numeric_spec (code : U32) :
    repertoire.is_numeric code = ok (decide (Charsets.IsNumeric code.val)) := by
  unfold repertoire.is_numeric
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsNumeric, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv]
  simp

theorem is_printable_spec (code : U32) :
    repertoire.is_printable code = ok (decide (Charsets.IsPrintable code.val)) := by
  unfold repertoire.is_printable
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsPrintable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv, List.mem_cons, List.not_mem_nil, or_false]
  simp only [U32.ofNat_val_eq]
  omega

theorem is_ia5_spec (code : U32) :
    repertoire.is_ia5 code = ok (decide (Charsets.IsIa5 code.val)) := by
  unfold repertoire.is_ia5
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsIa5, decide_eq_true_eq, UScalar.lt_equiv]
  simp

theorem is_visible_spec (code : U32) :
    repertoire.is_visible code = ok (decide (Charsets.IsVisible code.val)) := by
  unfold repertoire.is_visible
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsVisible, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
    UScalar.le_equiv]
  simp

theorem is_scalar_spec (code : U32) :
    repertoire.is_scalar code = ok (decide (Charsets.IsScalar code.val)) := by
  unfold repertoire.is_scalar
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsScalar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    UScalar.le_equiv, UScalar.lt_equiv, gt_iff_lt]
  simp only [U32.ofNat_val_eq]
  omega

theorem is_noncharacter_spec (code : U32) :
    repertoire.is_noncharacter code = ok (decide (Charsets.IsNoncharacter code.val)) := by
  unfold repertoire.is_noncharacter
  obtain ⟨low, hlow, hlowv⟩ := Library.ok_of_spec (U32.rem_spec code (y := 65536#u32) (by decide))
  rw [hlow, bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have hl : low.val = code.val % 0x10000 := by simpa using hlowv
  simp only [Charsets.IsNoncharacter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ge_iff_le, UScalar.le_equiv, UScalar.eq_equiv, hl]
  simp only [U32.ofNat_val_eq]
  omega

theorem is_ucs_spec (code : U32) :
    repertoire.is_ucs code = ok (decide (Charsets.IsUcs code.val)) := by
  unfold repertoire.is_ucs
  simp only [lift, bind_tc_ok, bind_ok]
  exact search_table _ _ table_2003 sorted_2003 code

/-- `is_ucs` answers `Charsets.isUcs`, the table lookup of `Charsets.IsUcs`. -/
theorem is_ucs_eq (code : U32) : repertoire.is_ucs code = ok (Charsets.isUcs code.val) := by
  rw [is_ucs_spec]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Charsets.isUcs_iff]

theorem is_bmp_spec (code : U32) :
    repertoire.is_bmp code = ok (decide (Charsets.IsBmp code.val)) := by
  unfold repertoire.is_bmp
  rw [is_ucs_spec, bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsBmp, Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv]
  simp only [U32.ofNat_val_eq]
  tauto

theorem is_private_use_2000_spec (code : U32) :
    repertoire.is_private_use_2000 code =
      ok (decide (Charsets.IsPrivateUse2000 code.val)) := by
  unfold repertoire.is_private_use_2000
  obtain ⟨low, hlow, hlowv⟩ := Library.ok_of_spec (U32.rem_spec code (y := 65536#u32) (by decide))
  rw [hlow, bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have hl : low.val = code.val % 0x10000 := by simpa using hlowv
  simp only [Charsets.IsPrivateUse2000, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, hl]
  simp only [U32.ofNat_val_eq]

theorem is_ucs_2000_spec (code : U32) :
    repertoire.is_ucs_2000 code = ok (decide (Charsets.IsUcs2000 code.val)) := by
  unfold repertoire.is_ucs_2000
  simp only [lift, bind_tc_ok, bind_ok]
  rw [search_table _ _ table_2000 sorted_2000 code, bind_ok, is_private_use_2000_spec, bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsUcs2000, Bool.or_eq_true, decide_eq_true_eq]

theorem is_bmp_2000_spec (code : U32) :
    repertoire.is_bmp_2000 code = ok (decide (Charsets.IsBmp2000 code.val)) := by
  unfold repertoire.is_bmp_2000
  simp only [lift, bind_tc_ok, bind_ok]
  exact search_table _ _ table_2000 sorted_2000 code


/-! ## The top theorems, in the terms of the spec alone -/

/-- `in_ranges` answers `Charsets.Ranges.Mem` on every table of nonempty ranges that
ascend with a gap between neighbours. -/
theorem in_ranges_rfc (table : Slice (U32 × U32)) (code : U32)
    (hok : ∀ i (h : i < table.val.length), (table.val[i]).1.val ≤ (table.val[i]).2.val)
    (hsorted : ∀ i j (hij : i < j) (hj : j < table.val.length),
      (table.val[i]'(by omega)).2.val < (table.val[j]).1.val) :
    repertoire.in_ranges table code =
      ok (decide (Charsets.Ranges.Mem (table.val.map fun p => (p.1.val, p.2.val)) code.val)) :=
  in_ranges_spec table code
    (fun i h => by
      simp only [rows, List.getElem_map]
      exact hok i (by simpa [rows] using h))
    (fun i j hij hj => by
      simp only [rows, List.getElem_map]
      exact hsorted i j hij (by simpa [rows] using hj))

#print axioms in_ranges_spec
#print axioms in_ranges_rfc
#print axioms is_ucs_eq
#print axioms table_2003
#print axioms table_2000
#print axioms is_numeric_spec
#print axioms is_printable_spec
#print axioms is_ia5_spec
#print axioms is_visible_spec
#print axioms is_scalar_spec
#print axioms is_noncharacter_spec
#print axioms is_ucs_spec
#print axioms is_bmp_spec
#print axioms is_private_use_2000_spec
#print axioms is_ucs_2000_spec
#print axioms is_bmp_2000_spec

end CharsetsRepertoire
