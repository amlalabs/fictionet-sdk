import FictionetLayerUdp
import Library
import CoreProofs.Lemmas.Loop.For

/-! # A search over a slice for an element that hits

`any_loop_eq`: a loop that reads a slice from index `i` up and answers
`true` at the first element a test holds of, and `false` past the end,
answers whether any element from `i` on passes the test. `held4`, `held6`,
`any_group4` and `any_group6` are such loops; their effect files read them
through this. `find_loop_eq` is the same for a loop that answers the element
that hits, or `dflt` past the end (`source4_of`'s).

Both read the loop through `Loop.loopSearch_iff`, with one round of the loop
as the skip or hit of its index (`SliceSkip`, `SliceHit`); `slice_first`
gives the search's run for the first element from `i` on that passes. -/

open Aeneas Aeneas.Std Result Loop

set_option autoImplicit false

namespace UdpEffect

/-- Index `j` of `xs` is passed over: its element fails `p`. -/
def SliceSkip {α : Type} (xs : Slice α) (p : α → Bool) (j : Usize) : Prop :=
  ∀ h : j.val < xs.val.length, p (xs.val[j.val]'h) = false

/-- Index `j` of `xs` hits: its element passes `p`, and the search answers
`out` of it. -/
def SliceHit {α β : Type} (xs : Slice α) (p : α → Bool) (out : α → β) (j : Usize) (r : β) :
    Prop :=
  ∃ h : j.val < xs.val.length, p (xs.val[j.val]'h) = true ∧ r = out (xs.val[j.val]'h)

/-- An index of a slice is a `Usize`. -/
private theorem usize_of_lt {α : Type} (xs : Slice α) (j : Nat) (h : j < xs.val.length) :
    ∃ u : Usize, u.val = j := by
  have hb : j < 2 ^ UScalarTy.Usize.numBits := by
    have h1 := xs.property
    have h2 := UScalar.max_USize_eq
    rw [UScalar.max_def] at h2
    have h3 := Nat.one_le_two_pow (n := UScalarTy.Usize.numBits)
    omega
  exact ⟨UScalar.ofNatCore j hb, UScalar.ofNatCore_val_eq hb⟩

/-- The search over `xs` from `start` stops at the first element that passes
`p`, answering `out` of it, or answers `dflt` when none does. -/
theorem slice_first {α β : Type} (xs : Slice α) (p : α → Bool) (out : α → β) (dflt : β)
    (start : Usize) :
    LoopFirst (Slice.len xs) (SliceSkip xs p) (SliceHit xs p out) dflt start
      (((xs.val.drop start.val).find? p).elim dflt out) := by
  rcases hf : (xs.val.drop start.val).find? p with _ | x
  · refine .none (fun j h1 h2 hj => ?_)
    have hnone := List.find?_eq_none.1 hf
    have hmem : xs.val[j.val]'hj ∈ xs.val.drop start.val :=
      List.mem_iff_getElem.2 ⟨j.val - start.val, by simp only [List.length_drop]; omega,
        by rw [List.getElem_drop]; congr 1; omega⟩
    simpa using hnone _ hmem
  · obtain ⟨hpx, k, hk, hkx, hbefore⟩ := List.find?_eq_some_iff_getElem.1 hf
    have hk' : start.val + k < xs.val.length := by simp only [List.length_drop] at hk; omega
    obtain ⟨i, hi⟩ := usize_of_lt xs (start.val + k) hk'
    have hxi : xs.val[i.val]'(by omega) = x := by
      rw [← hkx, List.getElem_drop]; congr 1
    refine .hit (i := i) (by omega) (by rw [Slice.len_val]; simp only [Slice.length]; omega)
      (fun j h1 h2 hj => ?_) ⟨by omega, by rw [hxi]; exact hpx, by rw [hxi]; rfl⟩
    have hb := hbefore (j.val - start.val) (by omega)
    rw [List.getElem_drop] at hb
    have he : start.val + (j.val - start.val) = j.val := by omega
    simp only [he, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    exact hb

/-- A search loop over `xs` with test `p` that answers `out` of the first
element from index `i` on that passes `p`, or `dflt` when none does. -/
private theorem search_loop_eq {α β : Type} (xs : Slice α) (p : α → Bool) (out : α → β)
    (dflt : β) (loop : Usize → Result β)
    (done : ∀ i : Usize, ¬ i.val < xs.length → loop i = ok dflt)
    (step : ∀ (i i1 : Usize) (x : α), i.val < xs.length → Slice.index_usize xs i = ok x →
      i + 1#usize = ok i1 → loop i = if p x then ok (out x) else loop i1) :
    ∀ i : Usize, loop i = ok (((xs.val.drop i.val).find? p).elim dflt out) := by
  intro i
  refine (loopSearch_iff loop (Slice.len xs) (SliceSkip xs p) (SliceHit xs p out) dflt
    (fun j r past => ?_) (fun j j1 r below inc => ?_) i _).2 (slice_first xs p out dflt i)
  · rw [Slice.len_val] at past
    rw [done j past]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · rw [Slice.len_val] at below
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec xs j below)
    have hxj : x = xs.val[j.val]'below := hxv
    rw [step j j1 x below hx inc]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        exact .inr ⟨fun hj => by rw [← hxj]; exact hp, h⟩
      · rintro (⟨hj, hpj, -⟩ | ⟨-, h⟩)
        · rw [← hxj, hp] at hpj; cases hpj
        · exact h
    · simp only [↓reduceIte]
      constructor
      · intro h
        exact .inl ⟨below, by rw [← hxj]; exact hp, by rw [← hxj]; exact (Library.ok_inj h).symm⟩
      · rintro (⟨hj, -, hr⟩ | ⟨hs, -⟩)
        · rw [hr, ← hxj]
        · have := hs below
          rw [← hxj, hp] at this; cases this

/-- A search loop over `xs` with test `p` answers whether any element of `xs`
from index `i` on passes `p`. -/
theorem any_loop_eq {α : Type} (xs : Slice α) (p : α → Bool) (loop : Usize → Result Bool)
    (done : ∀ i : Usize, ¬ i.val < xs.length → loop i = ok false)
    (step : ∀ (i i1 : Usize) (x : α), i.val < xs.length → Slice.index_usize xs i = ok x →
      i + 1#usize = ok i1 → loop i = if p x then ok true else loop i1) :
    ∀ i : Usize, loop i = ok ((xs.val.drop i.val).any p) := by
  intro i
  rw [search_loop_eq xs p (fun _ => true) false loop done step i]
  congr 1
  rcases hf : (xs.val.drop i.val).find? p with _ | x
  · simp only [Option.elim_none]
    exact (List.any_eq_false.2 (fun y hy => by simpa using List.find?_eq_none.1 hf y hy)).symm
  · simp only [Option.elim_some]
    exact (List.any_eq_true.2 ⟨x, List.mem_of_find?_eq_some hf, List.find?_some hf⟩).symm

/-- A search loop over `xs` with test `p` that answers the first element from
index `i` on that passes `p`, or `dflt` when none does. -/
theorem find_loop_eq {α : Type} (xs : Slice α) (p : α → Bool) (dflt : α)
    (loop : Usize → Result α)
    (done : ∀ i : Usize, ¬ i.val < xs.length → loop i = ok dflt)
    (step : ∀ (i i1 : Usize) (x : α), i.val < xs.length → Slice.index_usize xs i = ok x →
      i + 1#usize = ok i1 → loop i = if p x then ok x else loop i1) :
    ∀ i : Usize, loop i = ok (((xs.val.drop i.val).find? p).getD dflt) := by
  intro i
  rw [search_loop_eq xs p id dflt loop done step i]
  rcases (xs.val.drop i.val).find? p with _ | x <;> rfl

end UdpEffect
