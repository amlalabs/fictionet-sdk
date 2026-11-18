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

inductive Value where
  | null
  | boolean (value : Bool)
  | number (value : Decimal)
  | string (value : List Char)
  | array (items : List Value)
  | object (members : List (List Char × Value))
  deriving Repr

inductive Token where
  | null
  | boolean (value : Bool)
  | number (value : Decimal)
  | string (value : List Char)
  | leftBracket | rightBracket | leftBrace | rightBrace | colon | comma
  deriving Repr, DecidableEq

inductive Phrase where
  | value
  | items
  | afterItem
  | members
  | afterMember

abbrev Meaning : Phrase → Type
  | .value => Value
  | .items | .afterItem => List Value
  | .members | .afterMember => List (List Char × Value)

/-- The token grammar has an explicit remainder. The list productions consume
the closing delimiter, and the productions after a comma require another entry.
Each firing adds one to the work index. -/
inductive Reads : (phrase : Phrase) → List Token → Meaning phrase → List Token → Nat → Prop where
  | null : Reads .value (.null :: tail) .null tail 1
  | boolean : Reads .value (.boolean b :: tail) (.boolean b) tail 1
  | number : Reads .value (.number n :: tail) (.number n) tail 1
  | string : Reads .value (.string s :: tail) (.string s) tail 1
  | array : Reads .items input items tail work →
      Reads .value (.leftBracket :: input) (.array items) tail (work + 1)
  | object : Reads .members input members tail work →
      Reads .value (.leftBrace :: input) (.object members) tail (work + 1)
  | emptyItems : Reads .items (.rightBracket :: tail) [] tail 1
  | firstItem : Reads .value input value next work → Reads .afterItem next items tail extra →
      Reads .items input (value :: items) tail (work + extra + 1)
  | closeItems : Reads .afterItem (.rightBracket :: tail) [] tail 1
  | moreItems : Reads .value input value next work → Reads .afterItem next items tail extra →
      Reads .afterItem (.comma :: input) (value :: items) tail (work + extra + 1)
  | emptyMembers : Reads .members (.rightBrace :: tail) [] tail 1
  | firstMember : Reads .value input value next work → Reads .afterMember next members tail extra →
      Reads .members (.string name :: .colon :: input) ((name, value) :: members) tail
        (work + extra + 1)
  | closeMembers : Reads .afterMember (.rightBrace :: tail) [] tail 1
  | moreMembers : Reads .value input value next work → Reads .afterMember next members tail extra →
      Reads .afterMember (.comma :: .string name :: .colon :: input)
        ((name, value) :: members) tail (work + extra + 1)

/-- A single complete JSON value, with no unconsumed token. -/
def Document (tokens : List Token) (value : Value) : Prop :=
  ∃ work, Reads .value tokens value [] work

theorem value_cannot_start_at_close :
    ¬ Reads .value (.rightBracket :: tail) value rest work := by
  intro read
  cases read

theorem reads_unique (left : Reads phrase input value tail work)
    (right : Reads phrase input other rest steps) : value = other ∧ tail = rest := by
  induction left generalizing rest steps <;> cases right <;>
    (try rfl) <;>
    (try solve | exact ⟨rfl, rfl⟩
               | exact (value_cannot_start_at_close ‹_›).elim
               | grind)

theorem document_unique (left : Document tokens value) (right : Document tokens other) :
    value = other :=
  (reads_unique left.choose_spec right.choose_spec).1

/-- Each derivation consumes tokens and fires fewer than two productions per
consumed token. The list-head production itself consumes no terminal, so the
proof charges it against its two strict subderivations. -/
theorem reads_work (read : Reads phrase input value rest work) :
    work + 1 + 2 * rest.length ≤ 2 * input.length := by
  induction read <;> (try simp only [List.length_cons] at *) <;> omega

theorem reads_progress (read : Reads phrase input value rest work) :
    rest.length < input.length := by
  have bound := reads_work read
  omega

end JsonProtoSpec
