module

public import FictionetProtoJson.Groups.parse_literal_loop

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

def MatchesFrom (input text : Slice U8) (start offset : Nat) : Prop :=
  ∀ k, offset ≤ k → k < text.length → input.val[start + k]? = text.val[k]?

/-- The requested literal is a complete byte prefix at the given position. -/
def LiteralAt (input text : Slice U8) (start : Nat) : Prop :=
  start + text.length ≤ input.length ∧ MatchesFrom input text start 0

private theorem literal_loop_spec (input text : Slice U8) (start offset : Usize)
    (room : start.val + text.length ≤ input.length) (within : offset.val ≤ text.length) :
    WP.spec (parse.literal_loop input start text offset) (fun result =>
      match result with
      | .Ok ending => ending.val = start.val + text.length ∧
          MatchesFrom input text start.val offset.val
      | .Err e => e = .Syntax ∧ ¬ MatchesFrom input text start.val offset.val) := by
  induction rank : text.length - offset.val using Nat.strong_induction_on generalizing offset with
  | h remaining ih =>
    rw [parse.literal_loop]
    have inputBound := input.length_ineq
    by_cases atEnd : offset = Slice.len text
    · simp only [atEnd, ↓reduceIte]
      have sumFits : start.val + (Slice.len text).val ≤ Usize.max := by scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := start) (y := Slice.len text) sumFits)
      intro ending hEnding
      simp only [WP.spec_ok]
      refine ⟨by simpa using hEnding, ?_⟩
      intro k lower upper
      have afterLiteral : text.length ≤ k := by simpa using lower
      exact (Nat.not_lt_of_ge afterLiteral upper).elim
    · simp only [atEnd, ↓reduceIte]
      have offsetStrict : offset.val < text.length := by
        have different : offset.val ≠ text.length := by
          intro same
          apply atEnd
          exact UScalar.eq_of_val_eq (by simpa using same)
        omega
      have sumFits : start.val + offset.val ≤ Usize.max := by scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := start) (y := offset) sumFits)
      intro position hPosition
      have inputPos : position.val < input.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec input position inputPos)
      intro found hFound
      apply WP.spec_bind (Slice.index_usize_spec text offset offsetStrict)
      intro expected hExpected
      have byteAt : input.val[start.val + offset.val]? = some found := by
        rw [← hPosition, List.getElem?_eq_getElem inputPos, ← hFound]
      have expectedAt : text.val[offset.val]? = some expected := by
        rw [List.getElem?_eq_getElem offsetStrict, ← hExpected]
      by_cases same : found = expected
      · have different : (found != expected) = false := by simp [same]
        simp only [different, Bool.false_eq_true, ↓reduceIte]
        have textBound := text.length_ineq
        have nextFits : offset.val + (1#usize).val ≤ Usize.max := by scalar_tac
        apply WP.spec_bind (Usize.add_spec (x := offset) (y := 1#usize) nextFits)
        intro next hNext
        have nextVal : next.val = offset.val + 1 := hNext
        have nextWithin : next.val ≤ text.length := by omega
        have smaller : text.length - next.val < remaining := by omega
        apply WP.spec_mono (ih _ smaller next nextWithin rfl)
        intro result checked
        cases result with
        | Ok ending =>
          refine ⟨checked.1, ?_⟩
          intro k lower upper
          by_cases current : k = offset.val
          · subst k
            rw [byteAt, expectedAt, same]
          · exact checked.2 k (by omega) upper
        | Err error =>
          exact ⟨checked.1, fun allBytes => checked.2 (fun k lower upper =>
            allBytes k (by omega) upper)⟩
      · have different : (found != expected) = true := by simp [same]
        simp only [different, ↓reduceIte, WP.spec_ok]
        refine ⟨True.intro, ?_⟩
        intro allBytes
        have incompatible := allBytes offset.val (Nat.le_refl _) offsetStrict
        rw [byteAt, expectedAt] at incompatible
        exact same (Option.some.inj incompatible)

/-- The translated literal reader terminates. It returns the first byte
after the literal exactly when every literal byte matches in bounds. -/
theorem literal_spec (input text : Slice U8) (start : Usize)
    (validStart : start.val ≤ input.length) :
    WP.spec (parse.literal input start text) (fun result =>
      match result with
      | .Ok ending => ending.val = start.val + text.length ∧ LiteralAt input text start.val
      | .Err e => e = .Syntax ∧ ¬ LiteralAt input text start.val) := by
  unfold parse.literal
  apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
  intro available hAvailable
  have lengthAfterStart : available.val = input.length - start.val := hAvailable.1
  simp only [UScalar.lt_equiv, Slice.len_val]
  split
  · rename_i tooShort
    simp only [WP.spec_ok]
    exact ⟨True.intro, fun present => by have := present.1; omega⟩
  · rename_i enough
    have room : start.val + text.length ≤ input.length := by omega
    apply WP.spec_mono (literal_loop_spec input text start 0#usize room (by scalar_tac))
    intro result checked
    cases result with
    | Ok _ => exact ⟨checked.1, room, checked.2⟩
    | Err _ => exact ⟨checked.1, fun present => checked.2 present.2⟩

end JsonProtoSpec.Runtime
