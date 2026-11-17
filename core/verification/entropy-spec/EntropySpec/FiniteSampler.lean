module

public import EntropySpec

@[expose] public section

set_option autoImplicit false

/-! Executable rejection sampling within the existing keystream. The budget
is precisely the number of complete words remaining, not a retry policy.
The second result counts 64-bit draws, including rejected words. Generator
block invocations are the scalar operation at this abstraction boundary.
-/

namespace EntropySpec
namespace FiniteSampler

section

local instance (G : Generator) (s : Stream) (bound index : Nat) : Decidable (Accepts G s bound index) :=
  inferInstanceAs (Decidable (threshold bound ≤ wordAt G s index))

def scan (G : Generator) (s : Stream) (bound : Nat) (index : Nat) : Nat → Option (Nat × Stream) × Nat
  | 0 => (none, 0)
  | remaining + 1 =>
      if Accepts G s bound index then
        (some (wordAt G s index % bound, s.skip (8 * (index + 1))), 1)
      else
        let next := scan G s bound (index + 1) remaining
        (next.1, next.2 + 1)

end

theorem scan_work (G : Generator) (s : Stream) (bound index remaining : Nat) :
    (scan G s bound index remaining).2 ≤ remaining := by
  induction remaining generalizing index with
  | zero => simp [scan]
  | succ remaining ih =>
    simp only [scan]
    split
    · simp
    · have := ih (index + 1); omega

theorem scan_none (G : Generator) (s : Stream) (bound index remaining : Nat)
    (reject : ∀ k, index ≤ k → k < index + remaining → ¬ Accepts G s bound k) :
    (scan G s bound index remaining).1 = none := by
  induction remaining generalizing index with
  | zero => rfl
  | succ remaining ih =>
    have head := reject index (by omega) (by omega)
    simp only [scan, head, ↓reduceIte]
    exact ih (index + 1) (fun k lower upper => reject k (by omega) (by omega))

theorem scan_first (G : Generator) (s : Stream) (bound index remaining first : Nat)
    (lower : index ≤ first) (upper : first < index + remaining)
    (accepted : Accepts G s bound first)
    (reject : ∀ k, index ≤ k → k < first → ¬ Accepts G s bound k) :
    (scan G s bound index remaining).1 =
      some (wordAt G s first % bound, s.skip (8 * (first + 1))) := by
  induction remaining generalizing index with
  | zero => omega
  | succ remaining ih =>
    by_cases same : index = first
    · subst index
      simp [scan, accepted]
    · have earlier : index < first := by omega
      have head := reject index (by omega) earlier
      simp only [scan, head, ↓reduceIte]
      exact ih (index + 1) (by omega) (by omega)
        (fun k lo hi => reject k (by omega) hi)

def remaining (s : Stream) : Nat := (keystreamLength - s.pos) / 8

/-- Every attempted word fits the existing stream boundary. This is the
bridge from the mathematical search index to the machine generator counter. -/
theorem word_fits (s : Stream) (index : Nat) (within : s.pos ≤ keystreamLength)
    (attempted : index < remaining s) : s.pos + 8 * (index + 1) ≤ keystreamLength := by
  unfold remaining at attempted
  omega

theorem block_counter_fits (s : Stream) (index offset : Nat)
    (within : s.pos ≤ keystreamLength) (attempted : index < remaining s) (byte : offset < 8) :
    (s.pos + 8 * index + offset) / 64 < 2 ^ 64 := by
  have fits := word_fits s index within attempted
  unfold keystreamLength at fits
  omega

def draw (G : Generator) (s : Stream) (bound : Nat) : Option (Nat × Stream) × Nat :=
  if s.pos ≤ keystreamLength then
    if bound = 0 then (some (0, s), 0) else scan G s bound 0 (remaining s)
  else (none, 0)

theorem draw_work (G : Generator) (s : Stream) (bound : Nat) :
    (draw G s bound).2 ≤ remaining s := by
  unfold draw
  split
  · split
    · simp
    · exact scan_work G s bound 0 (remaining s)
  · simp

open Classical in
/-- The finite search returns exactly the accepted result of the reference
that fits the stream, and refuses exactly when that reference cannot return
a fitting result. This includes streams with no accepted word anywhere. -/
theorem draw_eq (G : Generator) (s : Stream) (bound : Nat) :
    (draw G s bound).1 =
      match randomBelow G s bound with
      | some (value, after) => if after.pos ≤ keystreamLength then some (value, after) else none
      | none => none := by
  by_cases within : s.pos ≤ keystreamLength
  · by_cases zero : bound = 0
    · simp [draw, randomBelow, zero, within]
    · rw [draw, ite_eq_left within, ite_eq_right zero, randomBelow, ite_eq_right zero]
      by_cases accepted : ∃ k, Accepts G s bound k
      · rw [dite_eq_left accepted]
        let first := Nat.find accepted
        have yes : Accepts G s bound first := Nat.find_spec accepted
        have no : ∀ k, k < first → ¬ Accepts G s bound k :=
          fun k earlier => Nat.find_min accepted earlier
        by_cases fits : s.pos + 8 * (first + 1) ≤ keystreamLength
        · have upper : first < remaining s := by unfold remaining; omega
          rw [scan_first G s bound 0 (remaining s) first (by omega) (by omega) yes
            (fun k _ earlier => no k earlier)]
          dsimp only [Stream.skip]
          split
          · rfl
          · rename_i impossible; exact False.elim (impossible fits)
        · have limit : remaining s ≤ first := by unfold remaining; omega
          rw [scan_none G s bound 0 (remaining s) (fun k _ upper => no k (by omega))]
          dsimp only [Stream.skip]
          split
          · rename_i impossible; exact False.elim (fits impossible)
          · rfl
      · rw [dite_eq_right accepted]
        exact scan_none G s bound 0 (remaining s) (fun k _ _ yes => accepted ⟨k, yes⟩)
  · rw [draw, ite_eq_right within, randomBelow]
    split_ifs with zero accepted
    · simp [within]
    · have exhausted : ¬ s.pos + 8 * (Nat.find accepted + 1) ≤ keystreamLength := by omega
      dsimp only [Stream.skip]
      split
      · rename_i impossible; exact False.elim (exhausted impossible)
      · rfl
    · rfl

/-- Exhaustion is an explicit result after finite work, even for a generator
whose words are all rejected. -/
theorem exhausted (G : Generator) (s : Stream) (bound : Nat) (positive : bound ≠ 0)
    (empty : remaining s = 0) : draw G s bound = (none, 0) := by
  simp [draw, positive, empty, scan]

#print axioms draw_eq
#print axioms draw_work

end FiniteSampler
end EntropySpec
