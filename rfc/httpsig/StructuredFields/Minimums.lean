module

public import StructuredFields

@[expose] public section

/-! RFC 9651 §§3.1–3.3.7: the sizes every parser must support.

§3.1: "Parsers MUST support Lists containing at least 1024 members."
§3.1.1: "Parsers MUST support Inner Lists containing at least 256 members."
§3.1.2: "Parsers MUST support at least 256 parameters on an Item or Inner
List, and support parameter keys with at least 64 characters."
§3.2: "Parsers MUST support Dictionaries containing at least 1024 key/value
pairs and keys with at least 64 characters."
§3.3.3: "Parsers MUST support Strings (after any decoding) with at least 1024
characters."
§3.3.4: "Parsers MUST support Tokens with at least 512 characters."
§3.3.5: "Parsers MUST support Byte Sequences with at least 16384 octets after
decoding."
§3.3.7: "Parsers MUST support Dates whose values include all days in years 1
to 9999 (i.e., -62,135,596,800 to 253,402,214,400 delta seconds from
1970-01-01T00:00:00Z)." -/

namespace StructuredFields

/- RFC text (verbatim):
RFC 9651 3.1:
     Parsers MUST support Lists containing at least 1024 members.  Field
     specifications can constrain the types and cardinality of individual
     List values as they require.

RFC 9651 3.1.1:
     Parsers MUST support Inner Lists containing at least 256 members.
     Field specifications can constrain the types and cardinality of
     individual Inner List members as they require.

RFC 9651 3.1.2:
     Parsers MUST support at least 256 parameters on an Item or Inner
     List, and support parameter keys with at least 64 characters.  Field
     specifications can constrain the order of individual parameters, as
     well as their values' types as required.

RFC 9651 3.2:
     Parsers MUST support Dictionaries containing at least 1024 key/value
     pairs and keys with at least 64 characters.  Field specifications can
     constrain the order of individual Dictionary members, as well as
     their values' types as required.

RFC 9651 3.3.3:
     Parsers MUST support Strings (after any decoding) with at least 1024
     characters.

RFC 9651 3.3.4:
     Parsers MUST support Tokens with at least 512 characters.

RFC 9651 3.3.5:
     Parsers MUST support Byte Sequences with at least 16384 octets after
     decoding.

RFC 9651 3.3.7:
     Parsers MUST support Dates whose values include all days in years 1
     to 9999 (i.e., -62,135,596,800 to 253,402,214,400 delta seconds from
     1970-01-01T00:00:00Z).
-/
/-- The sizes of a parser's supported domain, one for each size RFC 9651
§§3.1–3.3.7 names. -/
structure Limits where
  listMembers : Nat
  innerMembers : Nat
  parameters : Nat
  dictionaryMembers : Nat
  keyChars : Nat
  stringChars : Nat
  tokenChars : Nat
  decodedBytes : Nat
  earliestDate : Int
  latestDate : Int

/- RFC text (verbatim):
RFC 9651 3.1:
     Parsers MUST support Lists containing at least 1024 members.  Field
     specifications can constrain the types and cardinality of individual
     List values as they require.

RFC 9651 3.1.1:
     Parsers MUST support Inner Lists containing at least 256 members.
     Field specifications can constrain the types and cardinality of
     individual Inner List members as they require.

RFC 9651 3.1.2:
     Parsers MUST support at least 256 parameters on an Item or Inner
     List, and support parameter keys with at least 64 characters.  Field
     specifications can constrain the order of individual parameters, as
     well as their values' types as required.

RFC 9651 3.2:
     Parsers MUST support Dictionaries containing at least 1024 key/value
     pairs and keys with at least 64 characters.  Field specifications can
     constrain the order of individual Dictionary members, as well as
     their values' types as required.

RFC 9651 3.3.3:
     Parsers MUST support Strings (after any decoding) with at least 1024
     characters.

RFC 9651 3.3.4:
     Parsers MUST support Tokens with at least 512 characters.

RFC 9651 3.3.5:
     Parsers MUST support Byte Sequences with at least 16384 octets after
     decoding.

RFC 9651 3.3.7:
     Parsers MUST support Dates whose values include all days in years 1
     to 9999 (i.e., -62,135,596,800 to 253,402,214,400 delta seconds from
     1970-01-01T00:00:00Z).
-/
/-- The minimum supported domain required by RFC 9651 §§3.1–3.3.7. -/
def MeetsMinimum (c : Limits) : Prop :=
  1024 ≤ c.listMembers ∧ 256 ≤ c.innerMembers ∧ 256 ≤ c.parameters ∧
  1024 ≤ c.dictionaryMembers ∧ 64 ≤ c.keyChars ∧ 1024 ≤ c.stringChars ∧ 512 ≤ c.tokenChars ∧
  16384 ≤ c.decodedBytes ∧ c.earliestDate ≤ -62135596800 ∧ 253402214400 ≤ c.latestDate

/- RFC text (verbatim):
RFC 9651 3.3.3:
     Parsers MUST support Strings (after any decoding) with at least 1024
     characters.

RFC 9651 3.3.4:
     Parsers MUST support Tokens with at least 512 characters.

RFC 9651 3.3.5:
     Parsers MUST support Byte Sequences with at least 16384 octets after
     decoding.

RFC 9651 3.3.7:
     Parsers MUST support Dates whose values include all days in years 1
     to 9999 (i.e., -62,135,596,800 to 253,402,214,400 delta seconds from
     1970-01-01T00:00:00Z).
-/
def BareWithin (c : Limits) : Bare → Prop
  | .string value => value.length ≤ c.stringChars
  | .token value => value.length ≤ c.tokenChars
  | .bytes value => value.length ≤ c.decodedBytes
  | .date seconds => c.earliestDate ≤ seconds ∧ seconds ≤ c.latestDate
  | _ => True

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Parsers MUST support at least 256 parameters on an Item or Inner
     List, and support parameter keys with at least 64 characters.  Field
     specifications can constrain the order of individual parameters, as
     well as their values' types as required.
-/
def ParametersWithin (c : Limits) (parameters : Parameters) : Prop :=
  parameters.length ≤ c.parameters ∧
    ∀ entry ∈ parameters, entry.1.length ≤ c.keyChars ∧ BareWithin c entry.2

/- RFC text (verbatim):
RFC 9651 3.1.2:
     Parsers MUST support at least 256 parameters on an Item or Inner
     List, and support parameter keys with at least 64 characters.  Field
     specifications can constrain the order of individual parameters, as
     well as their values' types as required.
-/
def ItemWithin (c : Limits) (item : Item) : Prop :=
  BareWithin c item.bare ∧ ParametersWithin c item.parameters

/- RFC text (verbatim):
RFC 9651 3.1.1:
     Parsers MUST support Inner Lists containing at least 256 members.
     Field specifications can constrain the types and cardinality of
     individual Inner List members as they require.

RFC 9651 3.1.2:
     Parsers MUST support at least 256 parameters on an Item or Inner
     List, and support parameter keys with at least 64 characters.  Field
     specifications can constrain the order of individual parameters, as
     well as their values' types as required.
-/
def MemberWithin (c : Limits) : Member → Prop
  | .item value => ItemWithin c value
  | .inner values parameters =>
    values.length ≤ c.innerMembers ∧ (∀ value ∈ values, ItemWithin c value) ∧
      ParametersWithin c parameters

/- RFC text (verbatim):
RFC 9651 3.1:
     Parsers MUST support Lists containing at least 1024 members.  Field
     specifications can constrain the types and cardinality of individual
     List values as they require.

RFC 9651 3.2:
     Parsers MUST support Dictionaries containing at least 1024 key/value
     pairs and keys with at least 64 characters.  Field specifications can
     constrain the order of individual Dictionary members, as well as
     their values' types as required.
-/
/-- A field value whose every size is within the limits `c`. -/
def FieldWithin (c : Limits) : Field → Prop
  | .item value => ItemWithin c value
  | .list values => values.length ≤ c.listMembers ∧ ∀ member ∈ values, MemberWithin c member
  | .dictionary entries =>
    entries.length ≤ c.dictionaryMembers ∧
      ∀ entry ∈ entries, entry.1.length ≤ c.keyChars ∧ MemberWithin c entry.2

/- RFC text (verbatim):
RFC 9651 3.1:
     Parsers MUST support Lists containing at least 1024 members.  Field
     specifications can constrain the types and cardinality of individual
     List values as they require.

RFC 9651 3.1.1:
     Parsers MUST support Inner Lists containing at least 256 members.
     Field specifications can constrain the types and cardinality of
     individual Inner List members as they require.

RFC 9651 3.1.2:
     Parsers MUST support at least 256 parameters on an Item or Inner
     List, and support parameter keys with at least 64 characters.  Field
     specifications can constrain the order of individual parameters, as
     well as their values' types as required.

RFC 9651 3.2:
     Parsers MUST support Dictionaries containing at least 1024 key/value
     pairs and keys with at least 64 characters.  Field specifications can
     constrain the order of individual Dictionary members, as well as
     their values' types as required.

RFC 9651 3.3.3:
     Parsers MUST support Strings (after any decoding) with at least 1024
     characters.

RFC 9651 3.3.4:
     Parsers MUST support Tokens with at least 512 characters.

RFC 9651 3.3.5:
     Parsers MUST support Byte Sequences with at least 16384 octets after
     decoding.

RFC 9651 3.3.7:
     Parsers MUST support Dates whose values include all days in years 1
     to 9999 (i.e., -62,135,596,800 to 253,402,214,400 delta seconds from
     1970-01-01T00:00:00Z).
-/
/-- The sizes RFC 9651 names: 1024 List members (§3.1), 256 Inner List
    members (§3.1.1), 256 parameters and 64-character keys (§3.1.2), 1024
    Dictionary members (§3.2), 1024-character Strings (§3.3.3), 512-character
    Tokens (§3.3.4), 16384-octet Byte Sequences (§3.3.5) and Dates from year 1
    to year 9999 (§3.3.7). -/
def rfcMinimum : Limits where
  listMembers := 1024
  innerMembers := 256
  parameters := 256
  dictionaryMembers := 1024
  keyChars := 64
  stringChars := 1024
  tokenChars := 512
  decodedBytes := 16384
  earliestDate := -62135596800
  latestDate := 253402214400

theorem rfcMinimum_meets : MeetsMinimum rfcMinimum := by
  simp [MeetsMinimum, rfcMinimum]

end StructuredFields
