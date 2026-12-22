module

public import FictionetProtoJson.Groups.parse_literal_loop
public import JsonProofs.Record.Common
import all FictionetProtoJson.Groups.parse_literal_loop

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result
open fictionet_proto_json

def MatchesFrom (input text : Slice U8) (start offset : Nat) : Prop :=
  ∀ k, offset ≤ k → k < text.length → input.val[start + k]? = text.val[k]?

/-- The requested literal is a complete byte prefix at the given position. -/
def LiteralAt (input text : Slice U8) (start : Nat) : Prop :=
  start + text.length ≤ input.length ∧ MatchesFrom input text start 0

abbrev LiteralResult := core.result.Result Usize fictionet_proto_json.Error

/-- A literal loop compares one input and one reference byte per attempt.
It stops at the first mismatch or returns after the final matched byte. -/
inductive LiteralLoopWork (input text : Slice U8) (start : Usize) : Usize → LiteralResult → Nat → Prop where
  | finished (allRead : offset = Slice.len text) (advance : start + Slice.len text = ok ending) :
      LiteralLoopWork input text start offset (.Ok ending) 0
  | mismatch (byte : input.val[start.val + offset.val]? = some actual)
      (expected : text.val[offset.val]? = some reference) (different : actual ≠ reference) :
      LiteralLoopWork input text start offset (.Err .Syntax) 1
  | matched (byte : input.val[start.val + offset.val]? = some actual)
      (expected : text.val[offset.val]? = some actual) (advanced : offset.val + 1 = next.val)
      (tail : LiteralLoopWork input text start next result comparisons) :
      LiteralLoopWork input text start offset result (comparisons + 1)

theorem LiteralLoopWork.bound {input text : Slice U8} {start offset : Usize}
    (work : LiteralLoopWork input text start offset result comparisons) :
    comparisons ≤ text.length - offset.val := by
  induction work with
  | finished => omega
  | mismatch _ found _ =>
    have within := (List.getElem?_eq_some_iff.mp found).1
    change _ < text.length at within
    omega
  | matched _ found advanced _ ih =>
    have within := (List.getElem?_eq_some_iff.mp found).1
    change _ < text.length at within
    omega

private theorem literal_loop_spec (input text : Slice U8) (start offset : Usize)
    (room : start.val + text.length ≤ input.length) (within : offset.val ≤ text.length) :
    WP.spec (parse.literal_loop input start text offset) (fun result =>
      (∃ comparisons, LiteralLoopWork input text start offset result comparisons) ∧
      (match result with
        | .Ok ending => ending.val = start.val + text.length ∧ MatchesFrom input text start.val offset.val
        | .Err e => e = .Syntax ∧ ¬ MatchesFrom input text start.val offset.val)) := by
  induction rank : text.length - offset.val using Nat.strong_induction_on generalizing offset with
  | h remaining ih =>
    rw [parse.literal_loop]
    have inputBound := input.length_ineq
    by_cases atEnd : offset = Slice.len text
    · simp only [atEnd, ↓reduceIte]
      have sumFits : start.val + (Slice.len text).val ≤ Usize.max := by scalar_tac
      obtain ⟨ending, advanced, hEnding⟩ :=
        ok_value (Usize.add_spec (x := start) (y := Slice.len text) sumFits)
      rw [advanced, bind_ok, WP.spec_ok]
      refine ⟨⟨0, .finished rfl advanced⟩, by simpa using hEnding, ?_⟩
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
        obtain ⟨⟨comparisons, work⟩, valid⟩ := checked
        refine ⟨⟨comparisons + 1, .matched byteAt (same.symm ▸ expectedAt) nextVal.symm work⟩, ?_⟩
        cases result with
        | Ok ending =>
          refine ⟨valid.1, ?_⟩
          intro k lower upper
          by_cases current : k = offset.val
          · subst k
            rw [byteAt, expectedAt, same]
          · exact valid.2 k (by omega) upper
        | Err error =>
          exact ⟨valid.1, fun allBytes => valid.2 (fun k lower upper =>
            allBytes k (by omega) upper)⟩
      · have different : (found != expected) = true := by simp [same]
        simp only [different, ↓reduceIte, WP.spec_ok]
        refine ⟨⟨1, .mismatch byteAt expectedAt same⟩, True.intro, ?_⟩
        intro allBytes
        have incompatible := allBytes offset.val (Nat.le_refl _) offsetStrict
        rw [byteAt, expectedAt] at incompatible
        exact same (Option.some.inj incompatible)

inductive LiteralWork (input text : Slice U8) (start : Usize) : LiteralResult → Nat → Prop where
  | short (insufficient : input.length - start.val < text.length) :
      LiteralWork input text start (.Err .Syntax) 0
  | scan (loop : LiteralLoopWork input text start 0#usize result comparisons) :
      LiteralWork input text start result comparisons

theorem LiteralWork.bound {input text : Slice U8} {start : Usize}
    (work : LiteralWork input text start result comparisons) : comparisons ≤ text.length := by
  cases work with
  | short => omega
  | scan loop => exact loop.bound.trans (Nat.sub_le ..)

structure LiteralWorkOutcome (input text : Slice U8) (start : Usize)
    (result : core.result.Result Usize fictionet_proto_json.Error) : Prop where
  work : ∃ comparisons, LiteralWork input text start result comparisons
  outcome : match result with
    | .Ok ending => ending.val = start.val + text.length ∧ LiteralAt input text start.val
    | .Err e => e = .Syntax ∧ ¬ LiteralAt input text start.val

/-- The translated literal reader terminates. Its actual pair comparisons
are bounded by the reference width, including on a truncated or mismatched input. -/
theorem literal_work_spec (input text : Slice U8) (start : Usize)
    (validStart : start.val ≤ input.length) :
    WP.spec (parse.literal input start text) (LiteralWorkOutcome input text start) := by
  unfold parse.literal
  apply WP.spec_bind (Usize.sub_spec (x := Slice.len input) (y := start) (by scalar_tac))
  intro available hAvailable
  have lengthAfterStart : available.val = input.length - start.val := hAvailable.1
  simp only [UScalar.lt_equiv, Slice.len_val]
  split
  · rename_i tooShort
    simp only [WP.spec_ok]
    exact
      { work := ⟨0, .short (by omega)⟩
        outcome := ⟨rfl, fun present => by have := present.1; omega⟩ }
  · rename_i enough
    have room : start.val + text.length ≤ input.length := by omega
    apply WP.spec_mono (literal_loop_spec input text start 0#usize room (by scalar_tac))
    intro result checked
    obtain ⟨⟨comparisons, work⟩, valid⟩ := checked
    refine { work := ⟨comparisons, .scan work⟩, outcome := ?_ }
    cases result with
    | Ok _ => exact ⟨valid.1, room, valid.2⟩
    | Err _ => exact ⟨valid.1, fun present => valid.2 present.2⟩

/-- The translated reader returns the first byte after the literal exactly
when every literal byte matches in bounds. -/
theorem literal_spec (input text : Slice U8) (start : Usize)
    (validStart : start.val ≤ input.length) :
    WP.spec (parse.literal input start text) (fun result =>
      match result with
      | .Ok ending => ending.val = start.val + text.length ∧ LiteralAt input text start.val
      | .Err e => e = .Syntax ∧ ¬ LiteralAt input text start.val) :=
  WP.spec_mono (literal_work_spec input text start validStart) fun r verified => by
    cases r <;> exact verified.outcome

end JsonProtoSpec.Runtime
