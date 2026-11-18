import TcpEngineSpec.ReassemblyWork

/-!
# Counted sorting and duplicate removal (check 5)

`reportBlocks` (RFC 2018 section 4) sorts the held octets into ranges with
`List.mergeSort` and removes repeated blocks with `List.eraseDups`. Both
are superlinear. This module gives each a counted mirror with the same
recursion, a value theorem (`*_value`: the mirror computes the spec's own
function) and its work: an upper bound and a lower bound, so the count
neither undercounts nor is vacuous.

Units: one per cell visited or produced and per comparison, plus one per
call.
-/

namespace TcpSpec.Work

set_option autoImplicit false

open List.MergeSort.Internal

/-- `List.merge` with its work: one per comparison and output cell, one for the end. -/
def mergeW {α : Type} (le : α → α → Bool) : List α → List α → List α × Nat
  | [], ys => (ys, 1)
  | x :: xs, [] => (x :: xs, 1)
  | x :: xs, y :: ys =>
    if le x y then
      let r := mergeW le xs (y :: ys)
      (x :: r.1, r.2 + 1)
    else
      let r := mergeW le (x :: xs) ys
      (y :: r.1, r.2 + 1)

theorem mergeW_value {α : Type} (le : α → α → Bool) (xs ys : List α) :
    (mergeW le xs ys).1 = List.merge xs ys le := by
  fun_induction mergeW le xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys h r ih => simp [List.merge, h, r, ih]
  | case4 x xs y ys h r ih => simp [List.merge, h, r, ih]

theorem mergeW_work {α : Type} (le : α → α → Bool) (xs ys : List α) :
    1 ≤ (mergeW le xs ys).2 ∧ (mergeW le xs ys).2 ≤ xs.length + ys.length + 1 := by
  fun_induction mergeW le xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys h r ih => simp only [r, List.length_cons] at ih ⊢; omega
  | case4 x xs y ys h r ih => simp only [r, List.length_cons] at ih ⊢; omega

/-- `List.mergeSort` with its work: the split walks the list, then the two
    halves are sorted and merged. -/
def mergeSortW {α : Type} (le : α → α → Bool) : List α → List α × Nat
  | [] => ([], 1)
  | [a] => ([a], 1)
  | a :: b :: xs =>
    let l := a :: b :: xs
    have : (l.take ((xs.length + 2 + 1) / 2)).length < xs.length + 2 := by
      simp only [l, List.length_take, List.length_cons]; omega
    have : (l.drop ((xs.length + 2 + 1) / 2)).length < xs.length + 2 := by
      simp only [l, List.length_drop, List.length_cons]; omega
    let left := mergeSortW le (l.take ((xs.length + 2 + 1) / 2))
    let right := mergeSortW le (l.drop ((xs.length + 2 + 1) / 2))
    let m := mergeW le left.1 right.1
    (m.1, left.2 + right.2 + m.2 + (xs.length + 2 + 1))
termination_by l => l.length

theorem mergeSortW_value {α : Type} (le : α → α → Bool) (l : List α) :
    (mergeSortW le l).1 = l.mergeSort le := by
  match l with
  | [] => simp [mergeSortW]
  | [a] => simp [mergeSortW]
  | a :: b :: xs =>
    have h1 : ((a :: b :: xs).take ((xs.length + 2 + 1) / 2)).length < xs.length + 2 := by
      simp only [List.length_take, List.length_cons]; omega
    have h2 : ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2)).length < xs.length + 2 := by
      simp only [List.length_drop, List.length_cons]; omega
    rw [mergeSortW, List.mergeSort]
    simp only [splitInTwo_fst, splitInTwo_snd, List.length_cons]
    rw [mergeW_value, mergeSortW_value le _, mergeSortW_value le _]
termination_by l.length

theorem mergeSortW_length {α : Type} (le : α → α → Bool) (l : List α) :
    (mergeSortW le l).1.length = l.length := by
  rw [mergeSortW_value, List.length_mergeSort]

/-- Sorting `n` cells costs at most `4 n² + 1` and at least `n`. -/
theorem mergeSortW_work {α : Type} (le : α → α → Bool) (l : List α) :
    l.length ≤ (mergeSortW le l).2 ∧ (mergeSortW le l).2 ≤ 4 * (l.length * l.length) + 1 := by
  match l with
  | [] => simp [mergeSortW]
  | [a] => simp [mergeSortW]
  | a :: b :: xs =>
    have h1 : ((a :: b :: xs).take ((xs.length + 2 + 1) / 2)).length < xs.length + 2 := by
      simp only [List.length_take, List.length_cons]; omega
    have h2 : ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2)).length < xs.length + 2 := by
      simp only [List.length_drop, List.length_cons]; omega
    have ihl := mergeSortW_work le ((a :: b :: xs).take ((xs.length + 2 + 1) / 2))
    have ihr := mergeSortW_work le ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2))
    have mw := mergeW_work le (mergeSortW le ((a :: b :: xs).take ((xs.length + 2 + 1) / 2))).1
      (mergeSortW le ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2))).1
    rw [mergeSortW_length, mergeSortW_length] at mw
    rw [mergeSortW]
    simp only [List.length_take, List.length_drop, List.length_cons] at ihl ihr mw ⊢
    generalize xs.length = n at *
    have ea : min ((n + 2 + 1) / 2) (n + 1 + 1) = (n + 3) / 2 := by omega
    have eb : n + 1 + 1 - (n + 2 + 1) / 2 = (n + 2) / 2 := by omega
    rw [ea] at ihl mw
    rw [eb] at ihr mw
    generalize ha : (n + 3) / 2 = x at *
    generalize hb : (n + 2) / 2 = y at *
    have sum : x + y = n + 2 := by omega
    have x1 : 1 ≤ x := by omega
    have y1 : 1 ≤ y := by omega
    have sq : (n + 2) * (n + 2) = x * x + 2 * (x * y) + y * y := by rw [← sum]; ring
    have xy1 : x ≤ x * y := Nat.le_mul_of_pos_right x y1
    have xy2 : y ≤ x * y := Nat.le_mul_of_pos_left y x1
    omega
termination_by l.length

/-- The duplicate removal of `List.eraseDupsBy` with its work: each cell is
    compared with the cells kept so far. -/
def eraseLoopW {α : Type} (r : α → α → Bool) : List α → List α → List α × Nat
  | [], bs => (bs.reverse, bs.length + 1)
  | a :: as, bs =>
    let w := eraseLoopW r as (if bs.any (r a) then bs else a :: bs)
    (w.1, w.2 + bs.length + 1)

theorem eraseLoopW_value {α : Type} (r : α → α → Bool) (as bs : List α) :
    (eraseLoopW r as bs).1 = List.eraseDupsBy.loop r as bs := by
  induction as generalizing bs with
  | nil => simp [eraseLoopW, List.eraseDupsBy.loop]
  | cons a as ih =>
    simp only [eraseLoopW, List.eraseDupsBy.loop]
    cases h : bs.any (r a) <;> simp [ih]

theorem eraseLoopW_work {α : Type} (r : α → α → Bool) (as bs : List α) :
    bs.length + 1 ≤ (eraseLoopW r as bs).2 ∧
      (eraseLoopW r as bs).2 ≤ (as.length + 1) * (as.length + bs.length + 1) := by
  induction as generalizing bs with
  | nil => simp [eraseLoopW]
  | cons a as ih =>
    simp only [eraseLoopW, List.length_cons]
    have step : (if bs.any (r a) = true then bs else a :: bs).length ≤ bs.length + 1 := by
      split <;> simp
    obtain ⟨lo, hi⟩ := ih (if bs.any (r a) = true then bs else a :: bs)
    generalize (if bs.any (r a) = true then bs else a :: bs).length = m at *
    have mono : (as.length + 1) * (as.length + m + 1) ≤ (as.length + 1) * (as.length + bs.length + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have grow : (as.length + 1) * (as.length + bs.length + 2) + bs.length + 1 ≤
        (as.length + 1 + 1) * (as.length + 1 + bs.length + 1) := by
      have e : (as.length + 1 + 1) * (as.length + 1 + bs.length + 1) =
          (as.length + 1) * (as.length + bs.length + 2) + (as.length + bs.length + 2) := by ring
      omega
    constructor <;> omega

/-- `List.eraseDups` with its work. -/
def eraseDupsW {α : Type} [BEq α] (l : List α) : List α × Nat := eraseLoopW (· == ·) l []

theorem eraseDupsW_value {α : Type} [BEq α] (l : List α) : (eraseDupsW l).1 = l.eraseDups := by
  unfold eraseDupsW List.eraseDups List.eraseDupsBy
  exact eraseLoopW_value _ l []

/-- Removing repeats from `n` cells costs at most `(n + 1)²` and at least one. -/
theorem eraseDupsW_work {α : Type} [BEq α] (l : List α) :
    1 ≤ (eraseDupsW l).2 ∧ (eraseDupsW l).2 ≤ (l.length + 1) * (l.length + 1) := by
  have := eraseLoopW_work (fun a b : α => a == b) l []
  simp only [List.length_nil, Nat.add_zero] at this
  exact this

#print axioms mergeSortW_value
#print axioms mergeSortW_work
#print axioms eraseDupsW_value
#print axioms eraseDupsW_work

end TcpSpec.Work
