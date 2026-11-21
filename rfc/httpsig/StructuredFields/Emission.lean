module

public import StructuredFields.Collections

@[expose] public section

namespace StructuredFields

/- RFC text (verbatim):
RFC 9651 4.1:
     1.  If the structure is a Dictionary or List and its value is empty
         (i.e., it has no members), do not serialize the field at all
         (i.e., omit both the field-name and field-value).
-/
/-- The two possible HTTP emission outcomes of RFC 9651 §4.1. -/
inductive FieldEmission where
  | omit
  | send (line : FieldLine)

/- RFC text (verbatim):
RFC 9651 4.1:
     1.  If the structure is a Dictionary or List and its value is empty
         (i.e., it has no members), do not serialize the field at all
         (i.e., omit both the field-name and field-value).

RFC 9651 3.1:
     An empty List is denoted by not serializing the field at all.  This
     implies that fields defined as Lists have a default empty value.

RFC 9651 3.2:
     As with Lists, an empty Dictionary is represented by omitting the
     entire field.  This implies that fields defined as Dictionaries have
     a default empty value.
-/
/-- Serialize a Structured Field for HTTP. Empty Lists and Dictionaries
    suppress the entire field line. -/
def emitFieldLine (location : Section) (name : List Char) : Field → Option FieldEmission
  | .list [] | .dictionary [] => some .omit
  | field => (fun bytes => .send ⟨location, name, bytes⟩) <$> serializeBytes field

theorem emit_empty_list (location : Section) (name : List Char) :
    emitFieldLine location name (.list []) = some .omit := rfl

theorem emit_empty_dictionary (location : Section) (name : List Char) :
    emitFieldLine location name (.dictionary []) = some .omit := rfl

/-- Every emitted line's value parses back to the originating field. -/
theorem emitted_field_roundTrip (location : Section) (name : List Char) (field : Field) (line : FieldLine)
    (emitted : emitFieldLine location name field = some (.send line)) :
    parseBytes (Kind.ofField field) line.value = some field := by
  unfold emitFieldLine at emitted
  split at emitted
  · cases emitted
  · cases emitted
  · obtain ⟨bytes, encoded, sent⟩ := Option.map_eq_some_iff.mp emitted
    have same := FieldEmission.send.inj sent
    cases same
    exact field_roundTrip _ _ encoded

end StructuredFields
