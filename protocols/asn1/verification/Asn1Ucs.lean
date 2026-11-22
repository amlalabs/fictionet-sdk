import Asn1ProtoSpec
import Library
import FictionetProtoAsn1

/-!
# The translated UCS lookup meets the repertoire of ISO/IEC 10646:2003

`ucs::is_ucs`, the binary search the contents check runs on every
character of UTF8String, UniversalString and BMPString, answers
`Charsets.isUcs` (`Charsets.IsUcs`, through `Charsets.isUcs_iff`).
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Asn1Ucs

/-- The table of the translation, as numbers. -/
theorem table_eq :
    (ucs.ASSIGNED.val.map fun p => (p.1.val, p.2.val)) = Charsets.Data.assigned40 := by
  unfold ucs.ASSIGNED
  decide +kernel

/-- Ranges in ascending order, each nonempty, with a gap between neighbours. -/
def sortedB : List (Nat × Nat) → Bool
  | a :: b :: t => decide (a.1 ≤ a.2) && decide (a.2 < b.1) && sortedB (b :: t)
  | [a] => decide (a.1 ≤ a.2)
  | [] => true

theorem sorted_table : sortedB Charsets.Data.assigned40 = true := by decide +kernel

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

abbrev L := Charsets.Data.assigned40

theorem L_length : L.length = 402 := by decide +kernel

theorem contains_iff (c : Nat) :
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

theorem index_eq (m : Usize) (hm : m.val < 402) :
    ∃ p : U32 × U32, Array.index_usize ucs.ASSIGNED m = ok p ∧
      p.1.val = (L[m.val]'(by rw [L_length]; exact hm)).1 ∧
      p.2.val = (L[m.val]'(by rw [L_length]; exact hm)).2 := by
  have hlen : m.val < ucs.ASSIGNED.val.length := by simp; exact hm
  have e := List.getElem_of_eq table_eq (i := m.val) (by simp; exact hm)
  simp only [List.getElem_map] at e
  refine ⟨ucs.ASSIGNED.val[m.val], ?_, ?_, ?_⟩
  · simp [Array.index_usize, List.getElem?_eq_getElem hlen]
  · simp only [L]; rw [← e]
  · simp only [L]; rw [← e]

theorem loop_spec (code : U32) : ∀ (n : Nat) (low high : Usize), high.val - low.val = n →
    low.val ≤ high.val → high.val ≤ 402 →
    (∀ j (h : j < L.length), j < low.val → L[j].2 < code.val) →
    (∀ j (h : j < L.length), high.val ≤ j → code.val < L[j].1) →
    ucs.is_ucs_loop code low high = ok (L.contains code.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro low high hn hlh hh hlo hhi
    rw [ucs.is_ucs_loop]
    by_cases hlt : low < high
    · have hlt' : low.val < high.val := by scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.sub_spec (x := high) (y := low) (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.div_spec i (y := 2#usize) (by simp))
      obtain ⟨m, hm, hmv⟩ := Library.ok_of_spec (Usize.add_spec (x := low) (y := i1) (by scalar_tac))
      simp only [hi, hi1, hm, bind_tc_ok, bind_ok]
      have hmv' : m.val = low.val + (high.val - low.val) / 2 := by
        rw [hmv, hi1v, hiv.1]; try simp
      have hm402 : m.val < 402 := by omega
      obtain ⟨⟨f, l⟩, hp, hp1, hp2⟩ := index_eq m hm402
      simp only [hp, bind_tc_ok, bind_ok]
      change (if code < f then _ else _) = _
      have hmL : m.val < L.length := by rw [L_length]; exact hm402
      have hf : f.val = (L[m.val]'hmL).1 := hp1
      have hl : l.val = (L[m.val]'hmL).2 := hp2
      have hsorted := sorted_lt L sorted_table
      have hok := sorted_ok L sorted_table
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
          have : L.contains code.val = true :=
            (contains_iff code.val).2 ⟨m.val, hmL, by rw [← hf]; exact h1',
              by rw [← hl]; exact h2'⟩
          rw [this]
    · simp only [hlt, ↓reduceIte]
      have : L.contains code.val = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨j, hj, h1, h2⟩ := (contains_iff code.val).1 h
        rcases Nat.lt_or_ge j low.val with hjl | hjl
        · have := hlo j hj hjl; omega
        · have := hhi j hj (by scalar_tac); omega
      rw [this]

/-- `is_ucs` answers `Charsets.isUcs`. -/
theorem is_ucs_eq (code : U32) : ucs.is_ucs code = ok (Charsets.isUcs code.val) := by
  unfold ucs.is_ucs
  simp only [lift, bind_tc_ok, bind_ok]
  have hlen : (Slice.len (Array.to_slice ucs.ASSIGNED)).val = 402 := by simp
  exact loop_spec code _ 0#usize _ rfl (by simp) (by rw [hlen]) (fun j _ h => by simp at h)
    (fun j hj h => by rw [hlen, ← L_length] at h; omega)

end Asn1Ucs
