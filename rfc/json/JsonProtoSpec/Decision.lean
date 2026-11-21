module

public import JsonProtoSpec.Grammar
import all JsonProtoSpec.Grammar

public section

namespace JsonProtoSpec

/- States no RFC rule: a derivation of ReadsOf found by the decision procedure. -/
structure Match (phrase : Phrase) {Text Number : Type} (input : List (TokenOf Text Number)) where
  value : MeaningOf Text Number phrase
  rest : List (TokenOf Text Number)
  work : Nat
  reads : ReadsOf phrase input value rest work

/- States no RFC rule: decides ReadsOf; the grammar is stated by ReadsOf. -/
/-- Decide a grammar phrase with structurally decreasing fuel. Successful
matches carry their grammar derivation and exact production count. -/
def recognize : Nat → (phrase : Phrase) → (input : List (TokenOf Text Number)) → Option (Match phrase input)
  | 0, _, _ => none
  | fuel + 1, .value, input =>
      match input with
      | .null :: rest => some ⟨.null, rest, 1, .null⟩
      | .boolean b :: rest => some ⟨.boolean b, rest, 1, .boolean⟩
      | .number n :: rest => some ⟨.number n, rest, 1, .number⟩
      | .string s :: rest => some ⟨.string s, rest, 1, .string⟩
      | .leftBracket :: tail => do
          let items ← recognize fuel .items tail
          return ⟨.array items.value, items.rest, items.work + 1, .array items.reads⟩
      | .leftBrace :: tail => do
          let members ← recognize fuel .members tail
          return ⟨.object members.value, members.rest, members.work + 1, .object members.reads⟩
      | _ => none
  | fuel + 1, .items, input =>
      match input with
      | .rightBracket :: rest => some ⟨[], rest, 1, .emptyItems⟩
      | tail => do
          let item ← recognize fuel .value tail
          let items ← recognize fuel .afterItem item.rest
          return ⟨item.value :: items.value, items.rest, item.work + items.work + 1,
            .firstItem item.reads items.reads⟩
  | fuel + 1, .afterItem, input =>
      match input with
      | .rightBracket :: rest => some ⟨[], rest, 1, .closeItems⟩
      | .comma :: tail => do
          let item ← recognize fuel .value tail
          let items ← recognize fuel .afterItem item.rest
          return ⟨item.value :: items.value, items.rest, item.work + items.work + 1,
            .moreItems item.reads items.reads⟩
      | _ => none
  | fuel + 1, .members, input =>
      match input with
      | .rightBrace :: rest => some ⟨[], rest, 1, .emptyMembers⟩
      | .string name :: .colon :: tail => do
          let item ← recognize fuel .value tail
          let members ← recognize fuel .afterMember item.rest
          return ⟨(name, item.value) :: members.value, members.rest, item.work + members.work + 1,
            .firstMember item.reads members.reads⟩
      | _ => none
  | fuel + 1, .afterMember, input =>
      match input with
      | .rightBrace :: rest => some ⟨[], rest, 1, .closeMembers⟩
      | .comma :: .string name :: .colon :: tail => do
          let item ← recognize fuel .value tail
          let members ← recognize fuel .afterMember item.rest
          return ⟨(name, item.value) :: members.value, members.rest, item.work + members.work + 1,
            .moreMembers item.reads members.reads⟩
      | _ => none

private theorem positive_work (read : @ReadsOf Text Number phrase input value rest work) : 0 < work := by
  cases read <;> omega

theorem recognize_complete (read : @ReadsOf Text Number phrase input value rest work) :
    ∀ fuel, work ≤ fuel → recognize fuel phrase input = some ⟨value, rest, work, read⟩ := by
  induction read <;> intro fuel h
  all_goals cases fuel with
    | zero => omega
    | succ fuel =>
      first
      | rfl
      | simp only [recognize]
        first
        | done
        | grind [value_cannot_start_at_close]

/- States no RFC rule: decides DocumentOf; the grammar is stated by DocumentOf. -/
def readDocument (tokens : List (TokenOf Text Number)) : Option (ValueOf Text Number) := do
  let found ← recognize (2 * tokens.length) .value tokens
  if found.rest.isEmpty then some found.value else none

/-- A finite token sequence either has a complete derivation or is refused.
The recognizer cannot run out of fuel on a grammatical document. -/
theorem readDocument_iff : readDocument tokens = some value ↔ DocumentOf tokens value := by
  constructor
  · unfold readDocument
    cases h : recognize (2 * tokens.length) .value tokens with
    | none => simp
    | some found =>
      change (if found.rest.isEmpty then some found.value else none) = some value → _
      split <;> rename_i empty
      · intro equal
        cases equal
        exact ⟨found.work, List.isEmpty_iff.mp empty ▸ found.reads⟩
      · simp
  · rintro ⟨work, read⟩
    have bound := reads_work read
    have enough : work ≤ 2 * tokens.length := by omega
    simp [readDocument, recognize_complete read _ enough]

theorem readDocument_refuses : readDocument tokens = none ↔ ¬∃ value, DocumentOf tokens value := by
  constructor
  · intro refused ⟨value, accepted⟩
    rw [readDocument_iff.mpr accepted] at refused
    cases refused
  · intro invalid
    cases found : readDocument tokens with
    | none => rfl
    | some value => exact (invalid ⟨value, readDocument_iff.mp found⟩).elim

end JsonProtoSpec
