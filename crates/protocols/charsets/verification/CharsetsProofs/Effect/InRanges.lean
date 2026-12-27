import Library
import FictionetProtoCharsets

/-! # `repertoire::in_ranges`, the one place proofs read it

Binary search over a table of closed, nonempty, strictly ascending ranges with a
gap between neighbours answers linear membership `rangesContains (rows table)`. -/

open Aeneas Aeneas.Std Result fictionet_proto_charsets

namespace CharsetsRepertoire

/-- The ranges of a translated table, as numbers. -/
def rows (table : Slice (U32 × U32)) : List (Nat × Nat) :=
  table.val.map fun p => (p.1.val, p.2.val)

/-- Membership of `c` in a list of closed ranges. -/
def rangesContains (L : List (Nat × Nat)) (c : Nat) : Bool :=
  L.any fun r => decide (r.1 ≤ c ∧ c ≤ r.2)

theorem rangesContains_iff (L : List (Nat × Nat)) (c : Nat) :
    rangesContains L c = true ↔ ∃ j, ∃ h : j < L.length, L[j].1 ≤ c ∧ c ≤ L[j].2 := by
  unfold rangesContains
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hc⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    simp only [decide_eq_true_eq] at hc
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
theorem in_ranges_loop_effect (table : Slice (U32 × U32)) (code : U32)
    (hok : ∀ i (h : i < (rows table).length), (rows table)[i].1 ≤ (rows table)[i].2)
    (hsorted : ∀ i j (hij : i < j) (hj : j < (rows table).length),
      (rows table)[i].2 < (rows table)[j].1) :
    ∀ (n : Nat) (low high : Usize), high.val - low.val = n →
    low.val ≤ high.val → high.val ≤ table.val.length →
    (∀ j (h : j < (rows table).length), j < low.val → (rows table)[j].2 < code.val) →
    (∀ j (h : j < (rows table).length), high.val ≤ j → code.val < (rows table)[j].1) →
    repertoire.in_ranges_loop table code low high = ok (rangesContains (rows table) code.val) := by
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
      simp only [hi, hi1, hm, bind_ok]
      have hmv' : m.val = low.val + (high.val - low.val) / 2 := by
        rw [hmv, hi1v, hiv.1]; try simp
      have hmlen : m.val < table.val.length := by omega
      obtain ⟨⟨f, l⟩, hp, hp1, hp2⟩ := index_eq table m hmlen
      simp only [hp, bind_ok]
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
          simp only [hm1, bind_ok]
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
          have : rangesContains (rows table) code.val = true :=
            (rangesContains_iff _ code.val).2 ⟨m.val, hmL, by rw [← hf]; exact h1',
              by rw [← hl]; exact h2'⟩
          rw [this]
    · simp only [hlt, ↓reduceIte]
      have : rangesContains (rows table) code.val = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨j, hj, h1, h2⟩ := (rangesContains_iff _ code.val).1 h
        rcases Nat.lt_or_ge j low.val with hjl | hjl
        · have := hlo j hj hjl; omega
        · have := hhi j hj (by scalar_tac); omega
      rw [this]

/-- Effect lemma of `repertoire::in_ranges`: on any sorted table of nonempty
ranges with gaps, it returns `rangesContains (rows table) code.val`. -/
theorem in_ranges_effect (table : Slice (U32 × U32)) (code : U32)
    (hok : ∀ i (h : i < (rows table).length), (rows table)[i].1 ≤ (rows table)[i].2)
    (hsorted : ∀ i j (hij : i < j) (hj : j < (rows table).length),
      (rows table)[i].2 < (rows table)[j].1) :
    repertoire.in_ranges table code = ok (rangesContains (rows table) code.val) := by
  unfold repertoire.in_ranges
  exact in_ranges_loop_effect table code hok hsorted _ 0#usize (Slice.len table) rfl (by simp)
    (by simp) (fun j _ h => by simp at h) (fun j hj h => by rw [rows_length] at hj; scalar_tac)

end CharsetsRepertoire
