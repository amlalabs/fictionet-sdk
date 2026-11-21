module

public import StructuredFields
public import StructuredFields.Collections
public import StructuredFields.ParsedValues

/-!
# Properties of the Structured Fields specification by itself

RFC 9651 has a parser that acts (§4.2: return the parsed value, or fail and
have the field ignored or the message treated as malformed) and a serializer
that acts (§4.1). The spec states them as `Parses`, `Serializes`, `Receiving`
and the codec obligation `Conforms`. This file proves, from the specification
alone:

* Satisfiable. The specification's own codec meets `Conforms`
  (`reference_conforms`), and the receiver that parses the combined value
  meets `Receiving` on every input (`receive_receiving`). The reader that
  accepts nothing, the writer that writes nothing and the receiver that
  ignores every field fail (`idleReader_fails`, `silentWriter_fails`,
  `ignoringReceiver_fails`).
* Wire format. Serializing then parsing gives the value back
  (`StructuredFields.field_roundTrip`), parsing then serializing gives a value
  that parses back to itself (`StructuredFields.parsed_value_roundTrip`), and a
  field value has at most one meaning (`parses_functional`). A field that does
  not parse is never partly accepted
  (`StructuredFields.invalid_field_never_partially_accepted`).
-/

public section

namespace StructuredFields.Properties

open StructuredFields

/-- The codec the specification states: `parseBytes` and `serializeBytes`. -/
theorem reference_conforms : Conforms parseBytes serializeBytes where
  parseComplete _ _ _ parsed := parsed
  parseSound _ _ _ read := read
  serializeComplete _ _ serialized := serialized
  serializeSound _ _ written := written

/-- A field value has one meaning. -/
theorem parses_functional (left : Parses kind input value) (right : Parses kind input other) :
    value = other := by
  unfold Parses at left right
  rw [left] at right
  exact Option.some.inj right

/-- The Item `1`, one octet. -/
theorem one_parses : Parses .item [49] (.item ⟨.integer 1, []⟩) := by
  unfold Parses
  decide +kernel

theorem one_serializes : Serializes (.item ⟨.integer 1, []⟩) [49] := by
  unfold Serializes
  decide +kernel

/-- A reader that accepts nothing fails RFC 9651 §4.2. -/
theorem idleReader_fails (write : Field → Option (List UInt8)) :
    ¬ Conforms (fun _ _ => none) write := fun conforms => by
  have := conforms.parseComplete _ _ _ one_parses
  simp at this

/-- A writer that writes nothing fails RFC 9651 §4.1. -/
theorem silentWriter_fails (read : Kind → List UInt8 → Option Field) :
    ¬ Conforms read (fun _ => none) := fun conforms => by
  have := conforms.serializeComplete _ _ one_serializes
  simp at this

/-- The receiver RFC 9651 §4.2 describes: parse the combined field value and
ignore the field when parsing fails. -/
def receive (kind : Kind) (location : Section) (name : List Char) (lines : List FieldLine) :
    Disposition :=
  match parseBytes kind (combine location name lines) with
  | some value => .accepted value
  | none => .ignored

theorem receive_receiving (kind : Kind) (location : Section) (name : List Char)
    (lines : List FieldLine) : Receiving kind location name lines (receive kind location name lines) := by
  unfold receive
  split
  · rename_i value parsed
    exact .accepted parsed
  · rename_i failed
    exact .ignored (.combined failed)

/-- One header line `Example: 1`. -/
def exampleLines : List FieldLine := [⟨.header, "example".toList, [49]⟩]

/-- A receiver that ignores every field fails RFC 9651 §4.2: a field that
parses may not be ignored. -/
theorem ignoringReceiver_fails :
    ¬ Receiving .item .header "example".toList exampleLines .ignored := by
  have combined : combine .header "example".toList exampleLines = [49] := by decide +kernel
  intro receiving
  cases receiving with
  | ignored failure =>
    cases failure with
    | combined failed =>
      rw [combined] at failed
      have := one_parses
      unfold Parses at this
      rw [this] at failed
      cases failed
    | perLine many _ =>
      have : (fieldValues .header "example".toList exampleLines).length = 1 := by decide +kernel
      omega

/-- Both obligations at once: the reference codec conforms and its receiver
meets §4.2 on every input, and it accepts the Item `1`. -/
theorem satisfiable :
    Conforms parseBytes serializeBytes ∧
      (∀ kind location name lines,
        Receiving kind location name lines (receive kind location name lines)) ∧
      receive .item .header "example".toList exampleLines = .accepted (.item ⟨.integer 1, []⟩) :=
  ⟨reference_conforms, receive_receiving, by decide +kernel⟩

end StructuredFields.Properties
