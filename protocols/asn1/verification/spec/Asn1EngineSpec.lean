import Asn1ProtoSpec

set_option autoImplicit false

/-!
# The ASN.1 engine's specification

What the element reader and the contents checker of `protocols/asn1` must do
to refine `Asn1ProtoSpec` under the distinguished encoding rules. The
protocol specification states X.690 as written and has no limits. The limits
below are the engine's own. X.690 permits none of them by name: 8.1.2.4
allows any tag number and 8.1.3.5 up to 126 length octets. An encoding past a
limit is refused with an error and is never given another reading, so the
limits make the engine incomplete beyond them and never unsound.

The engine reads elements without a schema, so its obligations are the ones
`Asn1ProtoSpec` states for one header and for the contents of one primitive
universal type: `readTlv` and `PrimDecodes`.
-/

namespace Asn1Spec.Engine

/-- The largest encoding of one element the engine reads, in octets. -/
def maxInput : Nat := 2 ^ 20

/-- The deepest nesting of constructed encodings the engine reads. -/
def maxDepth : Nat := 32

/-- The most octets after the first in a long-form length. -/
def maxLengthOctets : Nat := 4

/-- The largest tag number the engine holds. -/
def maxTagNumber : Nat := 2 ^ 32 - 1

/-- The most contents octets of an OBJECT IDENTIFIER the checker reads. -/
def maxOidOctets : Nat := 255

/-- The most contents octets of a UTCTime or GeneralizedTime the checker
reads. -/
def maxTimeOctets : Nat := 64

/-- A header within the engine's limits. -/
def HeaderWithinLimits (header : Header) : Prop :=
  header.tag.number ≤ maxTagNumber ∧ (base256 header.length).length ≤ maxLengthOctets ∧
    header.length ≤ maxInput

/-- The header reader refines X.690 8.1.2, 8.1.3 and 10.1 as `readIdentifier`
and `readLength` state them. A header it returns is the header the clauses
read, with the same octets left. A header within the limits that the clauses
read is returned. A header the clauses refuse is refused. -/
def HeaderReadCorrect (read : Bytes → Option (Header × Bytes)) : Prop :=
  ∀ bytes : Bytes,
    (∀ header rest, read bytes = some (header, rest) →
      ∃ after, readIdentifier bytes = .ok (header.tag, header.constructed, after) ∧
        readLength after = .ok (header.length, rest)) ∧
    (∀ tag constructed after length rest,
      readIdentifier bytes = .ok (tag, constructed, after) →
      readLength after = .ok (length, rest) →
      HeaderWithinLimits ⟨tag, constructed, length⟩ →
      read bytes = some (⟨tag, constructed, length⟩, rest))

/-- The primitive type the checker applies to a universal tag number
(X.680 8.4 Table 1). A BIT STRING is checked without named bits: whether a
type has a named bit list is the schema's knowledge (X.690 11.2.2). -/
def primKind : Nat → Option PrimKind
  | 1 => some .boolean
  | 2 => some .integer
  | 3 => some (.bitString false)
  | 4 => some .octetString
  | 5 => some .null
  | 6 => some .oid
  | 10 => some .enumerated
  | 12 => some (.string .utf8)
  | 18 => some (.string .numeric)
  | 19 => some (.string .printable)
  | 20 => some (.string .teletex)
  | 22 => some (.string .ia5)
  | 23 => some .utcTime
  | 24 => some .generalizedTime
  | 26 => some (.string .visible)
  | 28 => some (.string .universal)
  | 30 => some (.string .bmp)
  | _ => none

/-- `primKind` names each type by its own universal tag number. -/
theorem primKind_tagNumber (number : Nat) (kind : PrimKind)
    (found : primKind number = some kind) : kind.tagNumber = number := by
  unfold primKind at found
  split at found <;> first | (cases found; rfl) | cases found

/-- Contents within the checker's limits for the type with this number. -/
def ContentsWithinLimits (number : Nat) (contents : Bytes) : Prop :=
  contents.length ≤ maxInput ∧ (number = 6 → contents.length ≤ maxOidOctets) ∧
    (number = 23 ∨ number = 24 → contents.length ≤ maxTimeOctets)

/-- The contents checker refines `PrimDecodes` under DER, for every primitive
universal type in scope. Contents it accepts are the contents of some value
(X.690 8.2 to 8.8, 8.19, 8.23, 10.2, 11.1, 11.2, 11.4, 11.7, 11.8). Contents
of a value within the limits are accepted. So the checker accepts no
TeletexString that is not a DER coding in the registered sets (8.23.5, 11.4),
no UniversalString or BMPString with a position ISO/IEC 10646 does not
allocate or outside the control forms of 8.23.9, no UTF8String or IA5String
with an escape sequence (8.23.10, Table 3), and second 60 in a
GeneralizedTime only as the leap second `GenTimeContent` allows. -/
def ContentsCheckCorrect (check : Nat → Bytes → Bool) : Prop :=
  ∀ (number : Nat) (kind : PrimKind) (contents : Bytes), primKind number = some kind →
    (check number contents = true → ∃ value, PrimDecodes kind contents value) ∧
    (ContentsWithinLimits number contents → (∃ value, PrimDecodes kind contents value) →
      check number contents = true)

/-- X.690 10.2 and 8.9 to 8.12 for the form of a universal type under DER:
the string, time and other primitive types are primitive, SEQUENCE (16) and
SET (17) are constructed. -/
def formAllowed (number : Nat) (constructed : Bool) : Bool :=
  if number = 16 ∨ number = 17 then constructed
  else if (primKind number).isSome then !constructed
  else true

end Asn1Spec.Engine
