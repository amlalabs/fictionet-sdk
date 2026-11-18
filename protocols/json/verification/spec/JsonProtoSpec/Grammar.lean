module

public import Std

public section

namespace JsonProtoSpec

/-! JSON's structural grammar over lexical tokens. Objects retain their source
order so that order and duplicate checks can be stated independently of syntax. -/

/-- A nonzero decimal denotes the signed coefficient times ten to the scale.
The lexer supplies a coefficient with no trailing zero. -/
inductive Decimal where
  | zero
  | nonzero (negative : Bool) (coefficient : Nat) (scale : Int)
  deriving Repr, DecidableEq

inductive ValueOf (Text Number : Type) where
  | null
  | boolean (value : Bool)
  | number (value : Number)
  | string (value : Text)
  | array (items : List (ValueOf Text Number))
  | object (members : List (Text × ValueOf Text Number))
  deriving Repr

inductive TokenOf (Text Number : Type) where
  | null
  | boolean (value : Bool)
  | number (value : Number)
  | string (value : Text)
  | leftBracket | rightBracket | leftBrace | rightBrace | colon | comma
  deriving Repr, DecidableEq

abbrev Value := ValueOf (List Char) Decimal
abbrev Token := TokenOf (List Char) Decimal

inductive Phrase where
  | value
  | items
  | afterItem
  | members
  | afterMember

abbrev MeaningOf (Text Number : Type) : Phrase → Type
  | .value => ValueOf Text Number
  | .items | .afterItem => List (ValueOf Text Number)
  | .members | .afterMember => List (Text × ValueOf Text Number)

abbrev Meaning := MeaningOf (List Char) Decimal

/-- The token grammar has an explicit remainder. The list productions consume
the closing delimiter, and the productions after a comma require another entry.
Each firing adds one to the work index. -/
inductive ReadsOf {Text Number : Type} :
    (phrase : Phrase) → List (TokenOf Text Number) → MeaningOf Text Number phrase →
    List (TokenOf Text Number) → Nat → Prop where
  | null : ReadsOf .value (.null :: tail) .null tail 1
  | boolean : ReadsOf .value (.boolean b :: tail) (.boolean b) tail 1
  | number : ReadsOf .value (.number n :: tail) (.number n) tail 1
  | string : ReadsOf .value (.string s :: tail) (.string s) tail 1
  | array : ReadsOf .items input items tail work →
      ReadsOf .value (.leftBracket :: input) (.array items) tail (work + 1)
  | object : ReadsOf .members input members tail work →
      ReadsOf .value (.leftBrace :: input) (.object members) tail (work + 1)
  | emptyItems : ReadsOf .items (.rightBracket :: tail) [] tail 1
  | firstItem : ReadsOf .value input value next work → ReadsOf .afterItem next items tail extra →
      ReadsOf .items input (value :: items) tail (work + extra + 1)
  | closeItems : ReadsOf .afterItem (.rightBracket :: tail) [] tail 1
  | moreItems : ReadsOf .value input value next work → ReadsOf .afterItem next items tail extra →
      ReadsOf .afterItem (.comma :: input) (value :: items) tail (work + extra + 1)
  | emptyMembers : ReadsOf .members (.rightBrace :: tail) [] tail 1
  | firstMember : ReadsOf .value input value next work → ReadsOf .afterMember next members tail extra →
      ReadsOf .members (.string name :: .colon :: input) ((name, value) :: members) tail
        (work + extra + 1)
  | closeMembers : ReadsOf .afterMember (.rightBrace :: tail) [] tail 1
  | moreMembers : ReadsOf .value input value next work → ReadsOf .afterMember next members tail extra →
      ReadsOf .afterMember (.comma :: .string name :: .colon :: input)
        ((name, value) :: members) tail (work + extra + 1)

/-- A single complete JSON value, with no unconsumed token. -/
def DocumentOf (tokens : List (TokenOf Text Number)) (value : ValueOf Text Number) : Prop :=
  ∃ work, ReadsOf .value tokens value [] work

abbrev Reads := @ReadsOf (List Char) Decimal
abbrev Document := @DocumentOf (List Char) Decimal

theorem value_cannot_start_at_close :
    ¬ @ReadsOf Text Number .value (.rightBracket :: tail) value rest work := by
  intro read
  cases read

theorem reads_unique (left : @ReadsOf Text Number phrase input value tail work)
    (right : ReadsOf phrase input other rest steps) : value = other ∧ tail = rest := by
  induction left generalizing rest steps <;> cases right <;>
    (try rfl) <;>
    (try solve | exact ⟨rfl, rfl⟩
               | exact (value_cannot_start_at_close ‹_›).elim
               | grind)

theorem document_unique (left : @DocumentOf Text Number tokens value) (right : DocumentOf tokens other) :
    value = other :=
  (reads_unique left.choose_spec right.choose_spec).1

/-- Each derivation consumes tokens and fires fewer than two productions per
consumed token. The list-head production itself consumes no terminal, so the
proof charges it against its two strict subderivations. -/
theorem reads_work (read : @ReadsOf Text Number phrase input value rest work) :
    work + 1 + 2 * rest.length ≤ 2 * input.length := by
  induction read <;> (try simp only [List.length_cons] at *) <;> omega

theorem reads_progress (read : @ReadsOf Text Number phrase input value rest work) :
    rest.length < input.length := by
  have bound := reads_work read
  omega

end JsonProtoSpec
