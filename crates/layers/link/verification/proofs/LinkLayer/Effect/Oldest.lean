import CoreProofs.Lemmas.Loop.For
import Library

/-! # The request that waits longest

Link keeps two tables of neighbours that may have a request ready, one for ARP and one for Neighbor Discovery. Both are
searched for the place ready longest, the first of equals. `row i o` says that place `i` is read, and `o` is the time since
which its request is ready, if it is. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace LinkEffect

variable {row : Usize → Option U64 → Prop} {count : Usize}

/-- The better of `best`, a place with its time (`count` for none yet), and the place `i`. -/
def older (count i : Usize) : Option U64 → Usize × U64 → Usize × U64
  | none, best => best
  | some at_, best => if best.1 = count ∨ at_ < best.2 then (i, at_) else best

/-- `best` is no place, or one that is ready since its time. -/
def BestRead (row : Usize → Option U64 → Prop) (count : Usize) (best : Usize × U64) : Prop :=
  best.1 = count ∨ best.1.val < count.val ∧ row best.1 (some best.2)

theorem BestRead.next {i : Usize} {o : Option U64} {best : Usize × U64} (kept : BestRead row count best)
    (below : i.val < count.val) (read : row i o) : BestRead row count (older count i o best) := by
  cases o with
  | none => exact kept
  | some at_ =>
    simp only [older]
    split
    · exact .inr ⟨below, read⟩
    · exact kept

/-- One place searched. -/
def Searched (row : Usize → Option U64 → Prop) (count i : Usize) (best next : Usize × U64) : Prop :=
  ∃ o, row i o ∧ next = older count i o best

/-- `r` is the place ready longest, `count` for none. -/
def Oldest (row : Usize → Option U64 → Prop) (count r : Usize) : Prop :=
  ∃ at_, Loop.LoopFold count (Searched row count) 0#usize (count, 0#u64) (r, at_)

/-- A loop that takes the better of its place and the next at each step answers the oldest. -/
theorem oldest_iff (loop : Usize × U64 → Usize → Result Usize)
    (done : ∀ best i r, ¬ i.val < count.val → (loop best i = ok r ↔ r = best.1))
    (step : ∀ best i i1 r, i.val < count.val → i + 1#usize = ok i1 → BestRead row count best →
      (loop best i = ok r ↔ ∃ o, row i o ∧ loop (older count i o best) i1 = ok r)) (r : Usize) :
    loop (count, 0#u64) 0#usize = ok r ↔ Oldest row count r := by
  have search : ∀ k i best, count.val - i.val = k → BestRead row count best →
      (loop best i = ok r ↔ ∃ at_, Loop.LoopFold count (Searched row count) i best (r, at_)) := by
    intro k
    induction k with
    | zero =>
      intro i best left _
      rw [done best i r (by omega)]
      constructor
      · rintro rfl
        exact ⟨best.2, .done (by omega)⟩
      · rintro ⟨at_, run⟩
        cases run with
        | done => rfl
        | step below => omega
    | succ k ih =>
      intro i best left kept
      have below : i.val < count.val := by omega
      obtain ⟨i1, inc, after⟩ := Loop.loopIndex_next i count below
      rw [step best i i1 r below inc kept]
      constructor
      · rintro ⟨o, read, rest⟩
        obtain ⟨at_, rest⟩ := (ih i1 _ (by omega) (kept.next below read)).mp rest
        exact ⟨at_, .step below ⟨o, read, rfl⟩ inc rest⟩
      · rintro ⟨at_, run⟩
        cases run with
        | done past => exact absurd below past
        | step _ st inc' rest =>
          obtain ⟨o, read, rfl⟩ := st
          cases Library.ok_inj (inc.symm.trans inc')
          exact ⟨o, read, (ih i1 _ (by omega) (kept.next below read)).mpr ⟨at_, rest⟩⟩
  exact search _ _ _ rfl (.inl rfl)

/-- Where each place is read, there is an oldest. -/
theorem Oldest.exists (reads : ∀ i : Usize, i.val < count.val → ∃ o, row i o) : ∃ r, Oldest row count r :=
  have ⟨r, run, _⟩ := Loop.LoopFold.exists_of_invariant (Step := Searched row count) (fun _ _ => True) (fun _ => True)
    (i := 0#usize) (s := (count, 0#u64)) trivial
    (fun i _ _ below _ _ => have ⟨o, read⟩ := reads i below; ⟨_, ⟨o, read, rfl⟩, trivial⟩) fun _ _ _ _ => trivial
  ⟨r.1, r.2, run⟩

/-- None is ready, or the oldest is. -/
theorem Oldest.found {r : Usize} (oldest : Oldest row count r) :
    (r = count ∧ ∀ i : Usize, i.val < count.val → row i none) ∨ (r.val < count.val ∧ ∃ at_, row r (some at_)) := by
  obtain ⟨at_, run⟩ := oldest
  have search : ∀ {i : Usize} {best last : Usize × U64}, Loop.LoopFold count (Searched row count) i best last →
      (best.1 = count ∧ ∀ j : Usize, j.val < i.val → row j none) ∨ (best.1.val < count.val ∧ row best.1 (some best.2)) →
      (last.1 = count ∧ ∀ j : Usize, j.val < count.val → row j none) ∨
        (last.1.val < count.val ∧ row last.1 (some last.2)) := by
    intro i best last run
    induction run with
    | done past => exact Or.imp_left fun ⟨is, all⟩ => ⟨is, fun j below => all j (by omega)⟩
    | @step i i1 best _ _ below st inc _ ih =>
      obtain ⟨o, read, rfl⟩ := st
      intro before
      apply ih
      cases o with
      | some at_ =>
        simp only [older]
        split
        · exact .inr ⟨below, read⟩
        · exact .inr (before.resolve_left fun none_ => ‹¬ _› (Or.inl none_.1))
      | none =>
        refine before.imp_left fun ⟨is, all⟩ => ⟨is, fun j early => ?_⟩
        obtain ⟨_, inc', next⟩ := Loop.loopIndex_next i count below
        cases Library.ok_inj (inc.symm.trans inc')
        by_cases same : j.val = i.val
        · exact UScalar.eq_of_val_eq same ▸ read
        · exact all j (by omega)
  exact (search run (.inl ⟨rfl, fun _ below => absurd below (by simp)⟩)).imp_right fun ⟨below, read⟩ => ⟨below, at_, read⟩

end LinkEffect
