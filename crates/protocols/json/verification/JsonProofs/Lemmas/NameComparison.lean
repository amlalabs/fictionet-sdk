module

public import JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.Interface
public import JsonProofs.Effect.Lex.CompareStrings

@[expose] public section

namespace JsonProtoSpec

open Aeneas Aeneas.Std Result
open fictionet_proto_json

theorem scalarNameOrder_before (left right : List Char) :
    scalarNameOrder left right = .Before ↔ NameBefore left right := by
  induction left generalizing right with
  | nil => cases right <;> simp [scalarNameOrder, NameBefore]
  | cons a tail ih =>
    cases right with
    | nil => simp [scalarNameOrder, NameBefore]
    | cons b rest =>
      rw [NameBefore, List.cons_lex_cons_iff]
      by_cases h : a = b
      · subst b
        simpa [scalarNameOrder, NameBefore] using ih rest
      · have different : a.toNat ≠ b.toNat := by
          intro same
          exact h (Char.toNat_inj.mp same)
        rcases Nat.lt_or_gt_of_ne different with low | high
        · simp [scalarNameOrder, low]
        · simp [scalarNameOrder, high, Nat.not_lt_of_ge (Nat.le_of_lt high), h]

/-- The wrapper advances past the opening quotes and then compares names by
their decoded contents. -/
theorem translated_quoted_names
    (leftStart rightStart leftPosition rightPosition : Usize)
    (leftAdvance : leftStart + 1#usize = ok leftPosition)
    (rightAdvance : rightStart + 1#usize = ok rightPosition)
    (left : NameScalars input leftPosition leftChars)
    (right : NameScalars input rightPosition rightChars) :
    (lex.compare_strings input leftStart rightStart = ok (.Ok .Equal) ↔ leftChars = rightChars) ∧
    (lex.compare_strings input leftStart rightStart = ok (.Ok .Before) ↔
      NameBefore leftChars rightChars) := by
  rw [compare_strings_eq leftStart rightStart leftPosition rightPosition leftAdvance rightAdvance
    left right]
  exact ⟨by simpa using scalarNameOrder_equal leftChars rightChars,
    by simpa using scalarNameOrder_before leftChars rightChars⟩

end JsonProtoSpec
