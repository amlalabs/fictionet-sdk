import Charsets.Repertoire
import CharsetsProofs.Effect.InRanges
import CharsetsProofs.Effect.Checks
import CharsetsProofs.Effect.Tables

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

theorem rangesContains_eq_spec (L : List (Nat × Nat)) (c : Nat) :
    rangesContains L c = Charsets.Ranges.contains L c := rfl

/-- The search answers membership in the table, for every table of nonempty ranges
ascending with a gap between neighbours. -/
theorem in_ranges_spec (table : Slice (U32 × U32)) (code : U32)
    (hok : ∀ i (h : i < (rows table).length), (rows table)[i].1 ≤ (rows table)[i].2)
    (hsorted : ∀ i j (hij : i < j) (hj : j < (rows table).length),
      (rows table)[i].2 < (rows table)[j].1) :
    repertoire.in_ranges table code = ok (decide (Charsets.Ranges.Mem (rows table) code.val)) := by
  rw [in_ranges_effect table code hok hsorted, rangesContains_eq_spec]
  congr 1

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

theorem sorted_2003 : sortedB Charsets.Data.assigned40 = true := by decide +kernel

theorem sorted_2000 : sortedB Charsets.Data.assigned30 = true := by decide +kernel

/-- A search over a table equal to a sorted spec table answers that table. -/
theorem search_table (table : Slice (U32 × U32)) (L : Charsets.Ranges) (hL : rows table = L)
    (hs : sortedB L = true) (code : U32) :
    repertoire.in_ranges table code = ok (decide (L.Mem code.val)) := by
  subst hL
  exact in_ranges_spec table code (sorted_ok _ hs) (sorted_lt _ hs)

/-! ## Each check -/

theorem is_numeric_spec (code : U32) :
    repertoire.is_numeric code = ok (decide (Charsets.IsNumeric code.val)) := by
  rw [is_numeric_effect]
  congr 1

theorem is_printable_spec (code : U32) :
    repertoire.is_printable code = ok (decide (Charsets.IsPrintable code.val)) := by
  rw [is_printable_effect]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsPrintable, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem is_ia5_spec (code : U32) :
    repertoire.is_ia5 code = ok (decide (Charsets.IsIa5 code.val)) := by
  rw [is_ia5_effect]
  congr 1

theorem is_visible_spec (code : U32) :
    repertoire.is_visible code = ok (decide (Charsets.IsVisible code.val)) := by
  rw [is_visible_effect]
  congr 1

theorem is_scalar_spec (code : U32) :
    repertoire.is_scalar code = ok (decide (Charsets.IsScalar code.val)) := by
  rw [is_scalar_effect]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsScalar, decide_eq_true_eq, gt_iff_lt]
  omega

theorem is_noncharacter_spec (code : U32) :
    repertoire.is_noncharacter code = ok (decide (Charsets.IsNoncharacter code.val)) := by
  rw [is_noncharacter_effect]
  congr 1

theorem is_ucs_spec (code : U32) :
    repertoire.is_ucs code = ok (decide (Charsets.IsUcs code.val)) :=
  is_ucs_effect (search_table _ _ table_2003 sorted_2003 code)

/-- `is_ucs` answers `Charsets.isUcs`, the table lookup of `Charsets.IsUcs`. -/
theorem is_ucs_eq (code : U32) : repertoire.is_ucs code = ok (Charsets.isUcs code.val) := by
  rw [is_ucs_spec]
  congr 1

theorem is_bmp_spec (code : U32) :
    repertoire.is_bmp code = ok (decide (Charsets.IsBmp code.val)) := by
  rw [is_bmp_effect (is_ucs_spec code)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Charsets.IsBmp, Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem is_private_use_2000_spec (code : U32) :
    repertoire.is_private_use_2000 code =
      ok (decide (Charsets.IsPrivateUse2000 code.val)) := by
  rw [is_private_use_2000_effect]
  congr 1

theorem is_ucs_2000_spec (code : U32) :
    repertoire.is_ucs_2000 code = ok (decide (Charsets.IsUcs2000 code.val)) := by
  rw [is_ucs_2000_effect (search_table _ _ table_2000 sorted_2000 code) (is_private_use_2000_spec code)]
  congr 1

theorem is_bmp_2000_spec (code : U32) :
    repertoire.is_bmp_2000 code = ok (decide (Charsets.IsBmp2000 code.val)) :=
  is_bmp_2000_effect (search_table _ _ table_2000 sorted_2000 code)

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
