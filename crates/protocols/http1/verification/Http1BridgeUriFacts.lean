import Http1Reference.Target

import Http1Reference.Target.Theorems
/-! # Bridge facts: runs of class octets and pct-encoded triplets

`uri.rs` reads `*( class / pct-encoded )` as a run that ends where the next
octet is neither in the class nor the "%" of a triplet (`pctLen`). The
reference's `spanPct` reads the same run and refuses when the octet that ends
it is a "%". `spanPct_len` ties the two. This file imports no translation. -/

namespace Http1Bridge

open Http1Spec Http1Spec.Ref

/-- Whether "%" HEXDIG HEXDIG is at the front. -/
def pctAt : Bytes → Bool
  | x :: h1 :: h2 :: _ => x == bPercent && isHexdig h1 && isHexdig h2
  | _ => false

/-- The length of the leading scheme, or zero if it has no initial ALPHA. -/
def schemeLen : Bytes → Nat
  | [] => 0
  | x :: r => if isAlpha x then 1 + (r.takeWhile isSchemeChar).length else 0

/-- The length of the longest `*( class / pct-encoded )` at the front. -/
def pctLen (p : Byte → Bool) : Bytes → Nat
  | [] => 0
  | x :: r =>
    if p x then pctLen p r + 1
    else if pctAt (x :: r) then pctLen p (r.drop 2) + 3
    else 0
termination_by s => s.length
decreasing_by
  · simp
  · simp only [List.length_drop, List.length_cons]
    omega

theorem pctLen_nil (p : Byte → Bool) : pctLen p [] = 0 := by
  rw [pctLen]

theorem pctLen_cons (p : Byte → Bool) (x : Byte) (r : Bytes) :
    pctLen p (x :: r) =
      if p x then pctLen p r + 1
      else if pctAt (x :: r) then pctLen p (r.drop 2) + 3
      else 0 := by
  rw [pctLen]

/-- The run is the leading class octets, then a triplet and the rest of the
run, or nothing. -/
theorem pctLen_takeWhile (p : Byte → Bool) (s : Bytes) :
    pctLen p s = (s.takeWhile p).length +
      (if pctAt (s.drop (s.takeWhile p).length) then
        3 + pctLen p (s.drop ((s.takeWhile p).length + 3))
      else 0) := by
  induction s with
  | nil => simp [pctLen_nil, pctAt]
  | cons x r ih =>
    rw [pctLen_cons]
    by_cases hx : p x = true
    · rw [ite_eq_left hx, ih]
      simp only [List.takeWhile_cons, hx, ↓reduceIte, List.length_cons, List.drop_succ_cons]
      omega
    · rw [ite_eq_right hx]
      simp only [List.takeWhile_cons, hx, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.drop_zero, Nat.zero_add]
      by_cases ha : pctAt (x :: r) = true
      · rw [ite_eq_left ha, ite_eq_left ha]
        simp only [List.drop_succ_cons]
        omega
      · rw [ite_eq_right ha, ite_eq_right ha]

/-- The reference's `spanPct` reads the run `pctLen` measures, and refuses
exactly when the octet after the run is a "%". -/
theorem spanPct_len (p : Byte → Bool) (s : Bytes) :
    match spanPct p s with
    | some (a, _) => pctLen p s = a.length
    | none => ∃ t, s.drop (pctLen p s) = bPercent :: t ∧ pctAt (bPercent :: t) = false := by
  induction s using pctLen.induct p with
  | case1 => simp [spanPct_nil, pctLen_nil]
  | case2 x r hx ih =>
    rw [spanPct_cons, pctLen_cons, ite_eq_left hx, ite_eq_left hx]
    cases hs : spanPct p r with
    | none =>
      rw [hs] at ih
      simpa using ih
    | some q =>
      rw [hs] at ih
      simpa using ih
  | case3 x r hx ha ih =>
    rw [spanPct_cons, pctLen_cons, ite_eq_right hx, ite_eq_right hx, ite_eq_left ha]
    match r, ha, ih with
    | h1 :: h2 :: r', ha, ih =>
      simp only [pctAt, Bool.and_eq_true, beq_iff_eq] at ha
      obtain ⟨⟨hxp, hh1⟩, hh2⟩ := ha
      simp only [hxp, beq_self_eq_true, ↓reduceIte, hh1, hh2, Bool.and_self]
      simp only [List.drop_succ_cons, List.drop_zero] at ih ⊢
      cases hs : spanPct p r' with
      | none =>
        rw [hs] at ih
        simpa using ih
      | some q =>
        rw [hs] at ih
        simpa using ih
  | case4 x r hx ha =>
    rw [spanPct_cons, pctLen_cons, ite_eq_right hx, ite_eq_right hx, ite_eq_right ha]
    by_cases hp : x = bPercent
    · subst hp
      simp only [beq_self_eq_true, ↓reduceIte, List.drop_zero]
      match r, ha with
      | [], _ => exact ⟨[], rfl, rfl⟩
      | [h], _ => exact ⟨[h], rfl, rfl⟩
      | h1 :: h2 :: r', ha =>
        simp only [pctAt, beq_self_eq_true, Bool.true_and] at ha
        simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h1 :: h2 :: r', rfl, by simpa [pctAt] using ha⟩
    · simp [hp]

#print axioms pctLen_takeWhile
#print axioms spanPct_len

end Http1Bridge
