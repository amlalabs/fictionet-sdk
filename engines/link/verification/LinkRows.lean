import FictionetEngineLink
import Table

/-! # The engine's ordered tables

Every list `LinkEngineSpec.State` holds is an `ordered::Rows` in the Rust
engine (`engines/link/src/ordered.rs`). `RowsHolds r xs` says the table
holds `xs`, oldest first: `len` rows taken, then empty rows. The theorems
are about the translated functions: pushing onto a table with room
appends, and removing a row takes it out and shifts the later rows down.
They are the IP engine's (`IpRustFail.lean`) for the same code. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_link
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace LinkRows

/-- A row table holds `xs`, oldest first: `len` rows taken, then empty rows. -/
def RowsHolds {T : Type} {N : Usize} (r : ordered.Rows T N) (xs : List T) : Prop :=
  r.len.val = xs.length ∧ xs.length ≤ N.val ∧
    ∀ k, k < N.val → r.rows.val[k]? = some (xs[k]?)

theorem index_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) :
    ∃ x, Array.index_usize v i = ok x ∧ v.val[i.val]? = some x := by
  obtain ⟨x, hx, e⟩ := ok_of_spec (Array.index_usize_spec v i (by simpa using h))
  exact ⟨x, hx, by rw [e]; simp⟩

theorem index_mut_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) :
    ∃ x, Array.index_mut_usize v i = ok (x, Aeneas.Std.Array.set v i) ∧ v.val[i.val]? = some x := by
  obtain ⟨x, hx, e⟩ := index_ok v i h
  exact ⟨x, by simp [Array.index_mut_usize, hx], e⟩

theorem update_ok {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    Array.update v i x = ok (Aeneas.Std.Array.set v i x) := by
  obtain ⟨y, hy, e⟩ := ok_of_spec (Array.update_spec v i x (by simpa using h))
  rw [hy, e]

/-- The number of rows is the list's length. -/
theorem rows_len_spec {T : Type} {N : Usize} {r : ordered.Rows T N} {xs : List T}
    (h : RowsHolds r xs) : ordered.Rows.impl.len r = ok r.len ∧ r.len.val = xs.length :=
  ⟨rfl, h.1⟩

/-- Pushing onto a table with room appends. -/
theorem rows_push_spec {T : Type} {N : Usize} {r : ordered.Rows T N} {xs : List T}
    (h : RowsHolds r xs) (room : xs.length < N.val) (x : T) :
    ∃ r', ordered.Rows.push r x = ok (.Ok (), r') ∧ RowsHolds r' (xs ++ [x]) := by
  obtain ⟨hl, hn, hk⟩ := h
  have lenN : r.len.val < N.val := by omega
  have notFull : ¬ r.len ≥ N := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
  have lt : r.len < N := (UScalar.lt_equiv _ _).mpr lenN
  obtain ⟨o, ho, -⟩ := index_mut_ok r.rows r.len lenN
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := r.len) (y := 1#usize) (by scalar_tac))
  unfold ordered.Rows.push
  simp only [notFull, lt, decide_false, decide_true, Bool.false_or, massert, ↓reduceIte, ho,
    bind_ok, update_ok _ _ _ lenN, hi]
  refine ⟨_, rfl, by simp at hiv ⊢; omega, by simp; omega, fun k hk' => ?_⟩
  simp only [Aeneas.Std.Array.set_val_eq, List.getElem?_set]
  by_cases e : r.len.val = k
  · subst e
    simp [hl, hk', room]
  · have := hk k hk'
    simp only [e, ↓reduceIte, List.length_set, this]
    by_cases lt' : k < xs.length
    · simp [List.getElem?_append_left lt']
    · have : xs.length + 1 ≤ k := by omega
      simp [List.getElem?_eq_none (by simp; omega : (xs ++ [x]).length ≤ k),
        List.getElem?_eq_none (by omega : xs.length ≤ k)]

/-- The rows the shift of `remove` holds before row `j`, at `j` and after. -/
def shifted {T : Type} (xs : List T) (at_ j k : Nat) : Option T :=
  if k < j then (xs.eraseIdx at_)[k]? else if k = j then none else xs[k]?

theorem remove_loop_spec {T : Type} {N : Usize} (xs : List T) (len : Usize)
    (hlen : len.val = xs.length) (hN : xs.length ≤ N.val) (at_ : Nat) :
    ∀ n (j : Usize) (a : Array (Option T) N), xs.length - j.val = n → at_ ≤ j.val →
      j.val < xs.length → (∀ k, k < N.val → a.val[k]? = some (shifted xs at_ j.val k)) →
      ∃ a', ordered.Rows.remove_loop a len j = ok a' ∧
        ∀ k, k < N.val → a'.val[k]? = some ((xs.eraseIdx at_)[k]?)
  | n, j, a, hn, hat, hj, ha => by
    rw [ordered.Rows.remove_loop]
    obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    simp at hj1v
    simp only [hj1, bind_ok]
    by_cases more : j1 < len
    · have more' : j.val + 1 < xs.length := by have := (UScalar.lt_equiv _ _).mp more; omega
      have j1N : j1.val < N.val := by omega
      have jN : j.val < N.val := by omega
      obtain ⟨x, hx, hxv⟩ := index_mut_ok a j1 j1N
      have xv : x = xs[j.val + 1]? := by
        have := ha j1.val j1N
        rw [hxv] at this
        simp only [Option.some.injEq] at this
        rw [this, shifted, hj1v]
        simp
      have jlt : j < N := (UScalar.lt_equiv _ _).mpr jN
      obtain ⟨y, hy, -⟩ := index_mut_ok (Aeneas.Std.Array.set a j1 none) j
        (by simpa using jN)
      have next : ∀ k, k < N.val →
          (Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set a j1 none) j y) j
            x).val[k]? = some (shifted xs at_ j1.val k) := by
        intro k hk
        simp only [Aeneas.Std.Array.set_val_eq, List.getElem?_set, List.length_set]
        have hk' : k < a.val.length := by simpa using hk
        by_cases e1 : j.val = k
        · subst e1
          simp only [hk', and_self, ↓reduceIte, shifted, hj1v]
          rw [List.getElem?_eraseIdx]
          simp [xv, Nat.not_lt.mpr hat]
        · by_cases e2 : j1.val = k
          · subst e2
            simp [hk, hk', e1, shifted]
          · have := ha k hk
            have e2' : ¬ j.val + 1 = k := by rw [← hj1v]; exact e2
            simp only [e1, e2, e2', false_and, ↓reduceIte, this, Option.some.injEq, shifted, hj1v]
            by_cases lt : k < j.val
            · simp [lt, show k < j.val + 1 by omega]
            · have ne : ¬ k = j.val := fun h => e1 h.symm
              have ne' : ¬ k < j.val + 1 := by omega
              have ne'' : ¬ k = j.val + 1 := fun h => e2 (by rw [hj1v]; exact h.symm)
              simp [lt, ne, ne', ne'']
      obtain ⟨a', run, ha'⟩ := remove_loop_spec xs len hlen hN at_ (n - 1) j1 _ (by omega)
        (by omega) (by rw [hj1v]; exact more') next
      refine ⟨a', ?_, ha'⟩
      simp [more, hx, core.option.Option.take, jlt, massert, hy, update_ok _ _ _ jN, run]
    · have last : xs.length ≤ j.val + 1 := by
        have : ¬ len.val > j1.val := fun e => more ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [more, ↓reduceIte]
      refine ⟨a, rfl, fun k hk => ?_⟩
      rw [ha k hk, shifted]
      by_cases lt : k < j.val
      · simp [lt]
      · by_cases e : k = j.val
        · have past : (xs.eraseIdx at_).length ≤ k := by
            rw [List.length_eraseIdx_of_lt (by omega)]; omega
          rw [e] at past ⊢
          simp [List.getElem?_eq_none past]
        · have : xs.length ≤ k := by omega
          simp [lt, e, List.getElem?_eq_none this,
            List.getElem?_eq_none (by rw [List.length_eraseIdx_of_lt (by omega)]; omega :
              (xs.eraseIdx at_).length ≤ k)]
  termination_by n => n
  decreasing_by omega

/-- Removing a row inside the table takes it out and shifts the rest down. -/
theorem rows_remove_spec {T : Type} {N : Usize} {r : ordered.Rows T N} {xs : List T}
    (h : RowsHolds r xs) (i : Usize) (hi : i.val < xs.length) :
    ∃ r', ordered.Rows.remove r i = ok (some xs[i.val], r') ∧ RowsHolds r' (xs.eraseIdx i.val) := by
  obtain ⟨hl, hn, hk⟩ := h
  have iN : i.val < N.val := by omega
  have past : ¬ i ≥ r.len := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
  have inN : ¬ r.len > N := fun e => by have := (UScalar.lt_equiv _ _).mp e; omega
  obtain ⟨x, hx, hxv⟩ := index_mut_ok r.rows i iN
  have xv : x = some xs[i.val] := by
    have := hk i.val iN
    rw [hxv, List.getElem?_eq_getElem hi] at this
    simpa using this
  have start : ∀ k, k < N.val →
      (Aeneas.Std.Array.set r.rows i none).val[k]? = some (shifted xs i.val i.val k) := by
    intro k hk'
    simp only [Aeneas.Std.Array.set_val_eq, List.getElem?_set, shifted]
    have hk'' : k < r.rows.val.length := by simpa using hk'
    by_cases e : i.val = k
    · subst e; simp [hk', hk'']
    · rw [hk k hk']
      by_cases lt : k < i.val
      · simp [e, lt, List.getElem?_eraseIdx]
      · have : ¬ k = i.val := fun h => e h.symm
        simp [e, lt, this]
  obtain ⟨a', run, ha'⟩ := remove_loop_spec xs r.len hl hn i.val _ i _ rfl (le_refl _) hi start
  obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec (Usize.sub_spec (x := r.len) (y := 1#usize) (by
    have : (1#usize).val = 1 := by simp
    rw [this]; omega))
  unfold ordered.Rows.remove
  refine ⟨{ rows := a', len := l1 }, ?_, ?_, ?_, ha'⟩
  · simp [past, inN, hx, core.option.Option.take, xv, run, hl1]
  · simp at hl1v ⊢
    rw [List.length_eraseIdx_of_lt hi]
    omega
  · rw [List.length_eraseIdx_of_lt hi]; omega

#print axioms rows_push_spec
#print axioms rows_remove_spec

end LinkRows
