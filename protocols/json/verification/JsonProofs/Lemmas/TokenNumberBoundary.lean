module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProtoSpec.Grammar
import Mathlib.Data.List.Chain

public section

namespace JsonProtoSpec

private def numberDelimiter (token : Token) : Prop :=
  token = .comma ∨ token = .rightBracket ∨ token = .rightBrace

private def numberBoundary (tokens : List Token) : Prop :=
  ∀ token ∈ tokens.head?, numberDelimiter token

private def numberSeparates : Token → Token → Prop
  | .number _, follower => numberDelimiter follower
  | _, _ => True

private theorem after_item_boundary (read : Reads .afterItem tokens items tail work) :
    numberBoundary tokens := by
  cases read <;> simp [numberBoundary, numberDelimiter]

private theorem after_member_boundary (read : Reads .afterMember tokens members tail work) :
    numberBoundary tokens := by
  cases read <;> simp [numberBoundary, numberDelimiter]

private theorem read_number_boundaries (read : Reads phrase tokens value tail work)
    (boundary : phrase = .value → numberBoundary tail) (suffix : tail.IsChain numberSeparates) :
    tokens.IsChain numberSeparates := by
  induction read with
  | number => exact suffix.cons (boundary rfl)
  | firstItem valueRead restRead valueIH restIH =>
    exact valueIH (fun _ => after_item_boundary restRead) (restIH (by simp) suffix)
  | moreItems valueRead restRead valueIH restIH =>
    exact (valueIH (fun _ => after_item_boundary restRead) (restIH (by simp) suffix)).cons (by simp [numberSeparates])
  | firstMember valueRead restRead valueIH restIH =>
    have values := valueIH (fun _ => after_member_boundary restRead) (restIH (by simp) suffix)
    exact (values.cons (by simp [numberSeparates])).cons (by simp [numberSeparates])
  | moreMembers valueRead restRead valueIH restIH =>
    have values := valueIH (fun _ => after_member_boundary restRead) (restIH (by simp) suffix)
    exact ((values.cons (by simp [numberSeparates])).cons (by simp [numberSeparates])).cons
      (by simp [numberSeparates])
  | array _ ih | object _ ih =>
    exact (ih (by simp) suffix).cons (by simp [numberSeparates])
  | _ => exact suffix.cons (by simp [numberSeparates])

end JsonProtoSpec
