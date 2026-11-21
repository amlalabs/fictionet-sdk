module

public import Std

public section

namespace JsonProtoSpec

/-! JSON's structural grammar over lexical tokens. Objects retain their source
order so that order and duplicate checks can be stated independently of syntax. -/

/- RFC text (verbatim):
RFC 8259 6:
     The representation of numbers is similar to that used in most
     programming languages.  A number is represented in base 10 using
     decimal digits.  It contains an integer component that may be
     prefixed with an optional minus sign, which may be followed by a
     fraction part and/or an exponent part.  Leading zeros are not
     allowed.

RFC 8259 9:
     An implementation may set limits on the size of texts that it
     accepts.  An implementation may set limits on the maximum depth of
     nesting.  An implementation may set limits on the range and precision
     of numbers.  An implementation may set limits on the length and
     character contents of strings.
-/
/-- A nonzero decimal denotes the signed coefficient times ten to the scale.
The lexer supplies a coefficient with no trailing zero. -/
inductive Decimal where
  | zero
  | nonzero (negative : Bool) (coefficient : Nat) (scale : Int)
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 8259 3:
     A JSON value MUST be an object, array, number, or string, or one of
     the following three literal names:

        false
        null
        true

     The literal names MUST be lowercase.  No other literal names are
     allowed.

        value = false / null / true / object / array / number / string

        false = %x66.61.6c.73.65   ; false

        null  = %x6e.75.6c.6c      ; null

        true  = %x74.72.75.65      ; true
-/
inductive ValueOf (Text Number : Type) where
  | null
  | boolean (value : Bool)
  | number (value : Number)
  | string (value : Text)
  | array (items : List (ValueOf Text Number))
  | object (members : List (Text × ValueOf Text Number))
  deriving Repr

/- RFC text (verbatim):
RFC 8259 2:
     A JSON text is a sequence of tokens.  The set of tokens includes six
     structural characters, strings, numbers, and three literal names.

     A JSON text is a serialized value.  Note that certain previous
     specifications of JSON constrained a JSON text to be an object or an
     array.  Implementations that generate only objects or arrays where a
     JSON text is called for will be interoperable in the sense that all
     implementations will accept these as conforming JSON texts.

        JSON-text = ws value ws

     These are the six structural characters:

        begin-array     = ws %x5B ws  ; [ left square bracket

        begin-object    = ws %x7B ws  ; { left curly bracket

        end-array       = ws %x5D ws  ; ] right square bracket

        end-object      = ws %x7D ws  ; } right curly bracket

        name-separator  = ws %x3A ws  ; : colon

        value-separator = ws %x2C ws  ; , comma
-/
inductive TokenOf (Text Number : Type) where
  | null
  | boolean (value : Bool)
  | number (value : Number)
  | string (value : Text)
  | leftBracket | rightBracket | leftBrace | rightBrace | colon | comma
  deriving Repr, DecidableEq

/- States no RFC rule: names the grammar's nonterminals for ReadsOf. -/
inductive Phrase where
  | value
  | items
  | afterItem
  | members
  | afterMember

/- States no RFC rule: the result type of each nonterminal of ReadsOf. -/
abbrev MeaningOf (Text Number : Type) : Phrase → Type
  | .value => ValueOf Text Number
  | .items | .afterItem => List (ValueOf Text Number)
  | .members | .afterMember => List (Text × ValueOf Text Number)

/- States no RFC rule: MeaningOf for decoded strings. -/
abbrev Meaning := MeaningOf (List Char) Decimal

/- RFC text (verbatim):
RFC 8259 2:
        JSON-text = ws value ws

     These are the six structural characters:

        begin-array     = ws %x5B ws  ; [ left square bracket

        begin-object    = ws %x7B ws  ; { left curly bracket

        end-array       = ws %x5D ws  ; ] right square bracket

        end-object      = ws %x7D ws  ; } right curly bracket

        name-separator  = ws %x3A ws  ; : colon

        value-separator = ws %x2C ws  ; , comma

RFC 8259 3:
        value = false / null / true / object / array / number / string

RFC 8259 4:
     An object structure is represented as a pair of curly brackets
     surrounding zero or more name/value pairs (or members).  A name is a
     string.  A single colon comes after each name, separating the name
     from the value.  A single comma separates a value from a following
     name.  The names within an object SHOULD be unique.

        object = begin-object [ member *( value-separator member ) ]
                 end-object

        member = string name-separator value

RFC 8259 5:
     An array structure is represented as square brackets surrounding zero
     or more values (or elements).  Elements are separated by commas.

     array = begin-array [ value *( value-separator value ) ] end-array
-/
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

/- RFC text (verbatim):
RFC 8259 2:
     A JSON text is a serialized value.  Note that certain previous
     specifications of JSON constrained a JSON text to be an object or an
     array.  Implementations that generate only objects or arrays where a
     JSON text is called for will be interoperable in the sense that all
     implementations will accept these as conforming JSON texts.

        JSON-text = ws value ws
-/
/-- A single complete JSON value, with no unconsumed token. -/
def DocumentOf (tokens : List (TokenOf Text Number)) (value : ValueOf Text Number) : Prop :=
  ∃ work, ReadsOf .value tokens value [] work

/- States no RFC rule: ReadsOf for decoded strings. -/
abbrev Reads := @ReadsOf (List Char) Decimal
/- States no RFC rule: DocumentOf for decoded strings. -/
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
