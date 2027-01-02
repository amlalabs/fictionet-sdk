import Aeneas

/-! # A walk over a table for the smallest entry that suits

`SmallestFirst` is the answer: of the entries that suit, the smallest, and of several the first. `Walked` is what such a walk
knows when it came to an index. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackEffect

variable {S R : Type} [LinearOrder R] {suits : Usize → S → Prop} {rank : S → R}

/-- Of the entries that suit, `found` is the one with the least rank, and of several the first. -/
def SmallestFirst (suits : Usize → S → Prop) (rank : S → R) : Option Usize → Prop
  | none => ∀ i size, ¬ suits i size
  | some at_ => ∃ size, suits at_ size ∧ ∀ i other, suits i other →
      rank size ≤ rank other ∧ (i.val < at_.val → rank size < rank other)

/-- The walk came to `at_`. Of the entries before it `found` is the answer, with the size `fewest`. Without one, each entry
that suits is smaller than `fewest`. -/
structure Walked (suits : Usize → S → Prop) (rank : S → R) (at_ : Usize) (found : Option Usize) (fewest : S) : Prop where
  none_ : found = none → ∀ i size, suits i size → rank size < rank fewest
  some_ : ∀ i, found = some i → i.val < at_.val ∧ suits i fewest
  passed : ∀ i size, i.val < at_.val → suits i size →
    rank fewest ≤ rank size ∧ ∀ j, found = some j → i.val < j.val → rank fewest < rank size

namespace Walked

variable {at_ next : Usize} {found : Option Usize} {fewest size : S}

theorem start (most : ∀ i size, suits i size → rank size < rank fewest) : Walked suits rank 0#usize none fewest :=
  ⟨fun _ => most, nofun, fun _ _ before => absurd before (Nat.not_lt_zero _)⟩

variable (walked : Walked suits rank at_ found fewest)
include walked

/-- The entry at `at_` does not suit or is no smaller. -/
theorem pass (one : next.val = at_.val + 1) (larger : ∀ size, suits at_ size → rank fewest ≤ rank size) :
    Walked suits rank next found fewest where
  none_ := walked.none_
  some_ i is := ⟨by have := (walked.some_ i is).1; omega, (walked.some_ i is).2⟩
  passed i size before here := by
    obtain earlier | same : i.val < at_.val ∨ i.val = at_.val := by omega
    · exact walked.passed i size earlier here
    obtain rfl := UScalar.eq_of_val_eq same
    exact ⟨larger size here, fun j is later => absurd (walked.some_ j is).1 (by omega)⟩

/-- It suits, has one size, and is smaller. -/
theorem take (one : next.val = at_.val + 1) (here : suits at_ size) (single : ∀ other, suits at_ other → other = size)
    (less : rank size < rank fewest) : Walked suits rank next (some at_) size where
  none_ := nofun
  some_ i is := by cases is; exact ⟨by omega, here⟩
  passed i other before its := by
    obtain earlier | same : i.val < at_.val ∨ i.val = at_.val := by omega
    · have less := less.trans_le (walked.passed i other earlier its).1
      exact ⟨less.le, fun _ _ _ => less⟩
    obtain rfl := UScalar.eq_of_val_eq same
    exact ⟨single other its ▸ le_rfl, fun j is later => by cases is; omega⟩

/-- The walk can stop: no entry from `at_` on is smaller. -/
theorem stop (rest : ∀ i size, at_.val ≤ i.val → suits i size → rank fewest ≤ rank size) : SmallestFirst suits rank found := by
  have all i size (its : suits i size) : rank fewest ≤ rank size :=
    (Nat.lt_or_ge i.val at_.val).elim (fun before => (walked.passed i size before its).1) (rest i size · its)
  cases found with
  | none => exact fun i size its => (walked.none_ rfl i size its).not_ge (all i size its)
  | some j =>
    obtain ⟨before, its⟩ := walked.some_ j rfl
    exact ⟨fewest, its, fun i other here => ⟨all i other here,
      fun early => (walked.passed i other (early.trans before) here).2 j rfl early⟩⟩

end Walked

end StackEffect
