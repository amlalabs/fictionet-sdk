module

public import SignatureBase

@[expose] public section

namespace SignatureBase

private theorem takeWhile_all (p : UInt8 → Bool) (line : List UInt8)
    (all : ∀ b ∈ line, p b = true) : line.takeWhile p = line := by
  induction line with
  | nil => rfl
  | cons b rest ih =>
    rw [List.takeWhile_cons_of_pos (all b (by simp)),
      ih fun c member => all c (by simp [member])]

private theorem dropWhile_all (p : UInt8 → Bool) (line : List UInt8)
    (all : ∀ b ∈ line, p b = true) : line.dropWhile p = [] := by
  induction line with
  | nil => rfl
  | cons b rest ih =>
    rw [List.dropWhile_cons_of_pos (all b (by simp)),
      ih fun c member => all c (by simp [member])]

/-- A line without CR has no obsolete fold and is unchanged. -/
theorem unfoldWithin_plain (steps : Nat) (line : List UInt8) (plain : ∀ b ∈ line, b ≠ 13) :
    unfoldWithin steps line = line := by
  cases steps with
  | zero => rfl
  | succ steps =>
    have all : ∀ b ∈ line, (b != 13) = true := fun b member => by simpa using plain b member
    simp only [unfoldWithin, takeWhile_all _ line all, dropWhile_all _ line all]

/-- At the first CR, when LF and whitespace follow it: the text before the CR
    loses its trailing whitespace, one SP stands for the fold, and scanning
    resumes after the fold's whitespace. -/
theorem unfoldWithin_fold (steps : Nat) (text tail : List UInt8)
    (plain : ∀ b ∈ text, b ≠ 13) (follows : foldFollows tail = true) :
    unfoldWithin (steps + 1) (text ++ 13 :: tail) =
      withoutTrailingOWS text ++ 32 :: unfoldWithin steps ((tail.drop 1).dropWhile isOWS) := by
  have all : ∀ b ∈ text, (b != 13) = true := fun b member => by simpa using plain b member
  have kept : (text ++ 13 :: tail).takeWhile (· != 13) = text := by
    rw [List.takeWhile_append_of_pos all]
    simp
  have rest : (text ++ 13 :: tail).dropWhile (· != 13) = 13 :: tail := by
    rw [List.dropWhile_append_of_pos all]
    simp
  simp only [unfoldWithin, kept, rest, follows, ↓reduceIte]

/-- Dropping trailing whitespace never lengthens the text. -/
theorem withoutTrailingOWS_length_le (text : List UInt8) :
    (withoutTrailingOWS text).length ≤ text.length := by
  simp only [withoutTrailingOWS, List.length_reverse]
  exact Nat.le_trans (List.dropWhile_sublist (l := text.reverse) isOWS).length_le (by simp)

end SignatureBase
