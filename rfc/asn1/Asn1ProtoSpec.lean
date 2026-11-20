import Charsets.Repertoire
import Charsets.Iso2022

/-!
# DER for the types X.509 and private keys use

## Mandatory encoding rules

X.680 and X.690 use SHALL for the obligations that RFC 5280 section 4.1,
RFC 5958 section 7.1 and RFC 5915 section 4 import as DER. The table covers
the assigned types below; it does not claim the unresolved character
parameters described under Scope are checked. Names are in `Asn1Spec`
unless qualified. Receiver and sender obligations are `DecoderCorrect`
and `EncoderCorrect`, respectively.

| Source clause | Mandatory rule | Definition |
| --- | --- | --- |
| X.690 8.1.1, 8.1.2 | Identifier carries class, primitive/constructed form and tag number; high-tag digits are minimal and used only for numbers at least 31. | `identifierOctets`, `readIdentifier`, `readTagNumber` |
| X.690 8.1.3, 10.1 | Definite, minimal length; no reserved length octet; exactly that many contents octets. | `lengthOctets`, `LengthEncodable`, `readLength`, `readTlv`, `LengthsOk` |
| X.690 8.2, 11.1 | BOOLEAN is primitive with one contents octet, zero for false and FF for true. | `PrimDecodes`, `Enc.prim` |
| X.690 8.3 | INTEGER is nonempty minimal two's complement. | `IntegerContentOk`, `twosComplement`, `PrimDecodes` |
| X.690 8.4; X.680 20 | ENUMERATED uses INTEGER encoding and denotes an assigned enumeration value. | `PrimDecodes`, `Schema.ValueOk` |
| X.690 8.6, 10.2, 11.2 | BIT STRING is primitive, has an unused-bit count in 0..7, zero unused bits when empty, and zero padding. | `BitStringContent`, `Enc.prim` |
| X.690 11.2.2; X.680 22.7 | Named bits omit trailing zero bits; SIZE counts the abstract value, allowing equivalent trailing-zero spellings. | `BitStringContent`, `Enc.namedBits`, `SameValue.namedBits` |
| X.690 8.7, 10.2 | OCTET STRING uses primitive contents equal to the octets. | `PrimDecodes`, `Enc.prim` |
| X.690 8.8 | NULL is primitive with no contents. | `PrimDecodes`, `Enc.prim` |
| X.690 8.9 | SEQUENCE is constructed; required fields occur once in order, optional fields may be absent, and additions follow the declared fields. | `Enc.sequence`, `EncFields`, `Schema.closed` |
| X.690 8.10 | SEQUENCE OF is constructed and preserves item order. | `Enc.sequenceOf`, `EncItems` |
| X.690 8.11, 10.3 | SET is constructed and ordered by canonical tag order, including the selected CHOICE tag. | `Enc.set`, `HasTag`, `Tag.lt` |
| X.690 8.12, 11.6 | SET OF is constructed and ordered lexicographically by complete encodings padded with zero octets for comparison. | `Enc.setOf`, `PaddedLe` |
| X.690 8.13 | CHOICE encodes exactly the selected alternative without an extra wrapper. | `Enc.choice` |
| X.690 8.14 | EXPLICIT tagging adds one constructed wrapper; IMPLICIT tagging replaces the underlying tag, preserving form. | `Enc.explicit`, `Enc.implicit`, `Node.retag` |
| X.690 8.15 | An open value obeys the encoding rules of its assigned type. | `Enc.openType`, `OpenValid` |
| X.690 8.19 | OID first two arcs combine as 40 times the first plus the second; subsequent subidentifiers are nonempty minimal terminated base-128 groups. | `SubidGroup`, `firstArcs`, `OidContent` |
| X.690 8.23, 10.2; X.680 41 | Restricted strings are primitive and contain characters of the assigned repertoire and encoding. | `StringContent`, `TeletexContent`, `Charsets.IsPrintable`, `Charsets.Iso2022.Der` |
| X.690 8.23.5.4 | No announcers without permission from the ASN.1 user. | `Charsets.Iso2022.derCoding` |
| X.690 11.4 | Use the minimum designation/invocation coding with the specified initially designated sets. | `TeletexContent`, `Charsets.Iso2022.derCoding` |
| X.690 8.23.6; X.680 41 | UCS strings use their fixed character encoding, valid scalar repertoire and permitted control forms. | `StringContent`, `UcsControlContent`, `C1Representation`, `NoEscapeSequence` |
| X.690 11.5 | Do not encode components equal to their DEFAULT value. | `EncFields.present`, `EncFields.defaultOmitted`, `SameValue` |
| X.690 8.25, 11.7; X.680 46 | GeneralizedTime uses a valid calendar date, UTC Z, seconds, decimal point, no trailing fractional zero, and midnight 000000. | `GenTimeContent`, `ValidDate` |
| X.690 8.25, 11.8; X.680 47 | UTCTime uses a valid date, UTC Z and seconds; the two-digit year has the specified century interpretation. | `UtcTimeContent`, `UtcTime.fullYear`, `ValidDate` |
| X.680 25.6, 27.3, 29.3 | Optional/default SEQUENCE fields, SET fields and CHOICE alternatives have distinguishable tags. | `SeqTagsDistinct`, `SeqExtensionTagsDistinct`, `PairwiseTagsDisjoint`, `WellFormed` |
| X.680 31.2.9 | Do not implicitly tag an untagged CHOICE or open type. | `Schema.IsChoiceOrOpen`, `WellFormed.tagged` |
| X.680 51.5 | SIZE constrains abstract character, bit, octet or item count, not encoded byte length. | `Schema.SizeOk`, `Enc.sequenceOf`, `Enc.setOf` |
| X.690 7.4, 8.1.1 | Sender resolves assigned types and emits complete DER; receiver consumes exactly one value with no trailing data. | `Encodes`, `Decodes`, `MessageFails`, `Schema.closed` |

This file states the Distinguished Encoding Rules of ASN.1 in Lean, from the
standards alone and independent of any implementation:

* ITU-T X.690 (02/2021) | ISO/IEC 8825-1:2021, clause 8 (basic encoding),
  clause 10 (DER) and clause 11 (restrictions shared by CER and DER).
* ITU-T X.680 (02/2021) | ISO/IEC 8824-1:2021, for the universal tag table
  (8.4 Table 1), the canonical tag order (8.6), the distinct-tag rules (25.6,
  27.3, 29.3), the IMPLICIT restriction (31.2.9), the character sets of the
  restricted string types (41, Tables 9 and 10) and the time types (46, 47).

References of the form "X.690 8.3.2" or "X.680 47.3" name clauses of these two
documents. A few rules come from documents those clauses point to; each such
definition names its source.

## What the spec says

* `readTlv` reads one identifier, length and contents (X.690 8.1, 10.1) and
  says which header defect stops it.
* `PrimDecodes` states primitive contents and their values, subject to the
  remaining character-standard precision requirements below.
* `Enc` and `Decodes` describe receiver acceptance: DER for assigned types,
  and the visible envelope rules for unknown SEQUENCE additions. Those
  envelopes do not certify DER for an unknown actual type.
* `Encodes` states the sender's strict DER obligation. It closes opaque
  extension tails recursively, so the sender must list every component it
  emits and resolve every open field's assigned type. DER allows no
  alternative encodings of a value (X.690 7.4); the one place where the
  standards leave two is the parameter string of a control function in a
  TeletexString, stated below. An absent DEFAULT component decodes to its
  default value, and a default value is left out of encoding.
* `Fails` states which errors a decoder may report for an input that is not a
  valid encoding. Where several rules are broken at once, each of the matching
  errors is allowed; X.690 defines no error codes and fixes no checking order.
* `DecoderCorrect` and `EncoderCorrect` say what it means for an
  implementation to meet the spec.

## Scope

The universal types used by X.509 certificates and CRLs (RFC 5280) and by the
private key formats (PKCS #8 / RFC 5208 and RFC 5958, RSA keys in RFC 8017 A.1.2,
EC keys in RFC 5915): BOOLEAN, INTEGER, ENUMERATED, BIT STRING (with and
without named bits), OCTET STRING, NULL, OBJECT IDENTIFIER, UTF8String,
NumericString, PrintableString, TeletexString, IA5String, VisibleString,
UniversalString, BMPString, UTCTime, GeneralizedTime, SEQUENCE (with and
without an extension marker), SEQUENCE OF, SET, SET OF, CHOICE, explicitly and
implicitly tagged types, and open types (ANY / ANY DEFINED BY, X.690 8.15),
with SIZE constraints on strings and on SEQUENCE OF / SET OF.

The user of ASN.1 has not permitted announcers in this profile. X.690
8.23.5.4 forbids them without that explicit permission; its note leaves
application protocols to specify the manner of any permitted use.

## Remaining character-standard precision requirements

The external identifier collections referenced by some ISO/IEC 6429 control
parameters are not checked by `Charsets.Iso2022.csiParameters`. Its decimal separator form
does not specify other application-defined separator conventions (5.4.2 b)).
These are unresolved precision requirements, not scope exclusions;
the current character clauses must not be treated as a complete DER oracle.

## Control functions with parameters in a TeletexString

Registration 107 has CONTROL SEQUENCE INTRODUCER, so a TeletexString can
hold a control function with parameters, coded as a control sequence
(T.61 4.2.3.1 c), ISO/IEC 6429 5.4).

* The character. X.680 41: a value is a sequence of "characters from some
  specified collection of characters". X.680 3.8.1: an abstract character
  is "An abstract value which is used for the organization, control or
  representation of textual data." ISO/IEC 6429 4.2.24 makes a control
  function "An element of a character set", and 4.2.25 a control sequence
  its "coded representation". So the character is the control function with
  its parameter values, not the bytes of the sequence. X.680 3.8.2: an
  abstract value is defined "independently of how it is represented in any
  encoding".
* Its identity. ISO/IEC 6429 5.4.2 lets one function with the same
  parameter values be written in several ways: a parameter that takes its
  default (8.3) written out or left empty (5.4.2 e)), with or without
  leading zeros (f)), and with or without the trailing separators and
  defaults (h)). T.61 3.3.3.4 names the pair for SHS: `9B 20 4B` and
  `9B 30 20 4B`. `Charsets.Iso2022.csiMeaning` gives the parameter values of
  a spelling, `Charsets.Iso2022.Elem.Same` says two spellings are the same
  character, and `SameValue.teletex` makes them the same ASN.1 value.
* SIZE. X.680 51.5.4 counts characters, "interpreted according to the
  definition of the collection of characters used in the type, in
  particular, in relation to references to the standards, tables or
  registration numbers in a register". A control function with its
  parameters is one character of that collection, so it counts as one in
  every spelling (`Schema.SizeOk`, `Charsets.Iso2022.SameString.length_eq`).
* DER. No clause fixes one spelling. X.690 7.4 allows no alternative
  encodings, but clause 11 restricts only designation and invocation
  (11.4). T.61 4.2.3.1 c) forbids leading zeros and nothing more: 3.3.3.4
  has SHS both with its parameter and without, and 4.2.4.2 gives its coding
  as "CSI P1 . . . Pn 2/0 4/11". ISO/IEC 6429 5.4.2 says only what "may be
  omitted", and 2.3.3 has receivers take a default "both in explicit and in
  implicit representations". So this spec does not choose one, and a
  decoder accepts each spelling the type allows as the value with that
  spelling. What holds: a `Value` has at most one encoding; a TeletexString
  without control sequences has one encoding as an abstract value
  (`Charsets.Iso2022.Der.unique_of_plain`); two encodings of the same
  abstract TeletexString differ only in the parameter bytes of its control
  sequences (`Charsets.Iso2022.Der.coding_eq_iff`,
  `Charsets.Iso2022.derStep_same`). What does not hold: an abstract value
  with a control function that has two spellings has two encodings
  (`teletex_spellings_encode`), so an encoder is unique only once the
  spelling is given, as it is in a `Value`.

## Left out, with reasons

* REAL, EXTERNAL, INSTANCE OF, EMBEDDED PDV, CHARACTER STRING, RELATIVE-OID,
  ObjectDescriptor, VideotexString, GraphicString, GeneralString, TIME, DATE,
  TIME-OF-DAY, DATE-TIME, DURATION and the two OID-IRI types (X.690 8.5,
  8.16-8.18, 8.20-8.22, 8.24, 8.26, 11.3, 11.9): no field of RFC 5280,
  RFC 5208, RFC 5958, RFC 8017 or RFC 5915 has one of these types. Those
  formats also have open type fields (X.509 AttributeValue, AlgorithmIdentifier
  parameters, the OneAsymmetricKey extension additions), and X.690 8.15 lets
  such a field hold a value of any type. But the type of each value there is
  fixed by an object identifier, and the attribute types and algorithms the
  formats in scope define (RFC 5280 4.1.2.4 and Appendix A, RFC 8017 A.1 and
  A.2, RFC 5915, RFC 5958) give values of the types in scope only. So this
  spec does not accept a value of a left-out type inside an open type: a
  universal tag of one of these types there is rejected with `unexpectedTag`
  (`leftOutUniversal`, `OpenContentFails.leftOut`), and its contents are never
  passed on unchecked. X.690 11.4 is in scope: it covers every restricted
  character string type defined by reference to the International Register,
  TeletexString among them, and is stated in `Charsets.Iso2022.derCoding`.
* Extension markers on SET and CHOICE (X.680 27, 29, 52): no SET or CHOICE type
  in RFC 5280, RFC 5208, RFC 5958, RFC 8017 or RFC 5915 has one. SEQUENCE
  extension markers are in scope (RFC 5958 OneAsymmetricKey has one).
* The X.509, PKCS #8, RSA and EC key structures themselves (RFC 5280 4.1,
  RFC 5958 2, RFC 8017 A.1.2, RFC 5915 3): they are schemas written with this
  file's `Schema` type by the specs of those formats. This file is the
  encoding rules they share.
* Value constraints other than SIZE (for example a version INTEGER limited to
  certain numbers): X.690 8.1.1.4 says constraints do not change encodings,
  and those checks belong to the format that sets them. SIZE is kept because
  X.509 uses SIZE (1..MAX) to forbid empty lists.

## Sources besides X.690 and X.680

* The ISO International Register of Coded Character Sets to be used with
  Escape Sequences (ISO-IR), entries 6, 87, 102, 103, 106, 107, 126, 144,
  150, 153, 156, 164, 165 and 168: the sets that define TeletexString
  (X.680 41 Table 8). Each entry gives the set's escape sequences and its code
  table; positions marked "shall not be used" are not characters. The
  entries are held in `Charsets.Iso2022`, with the code structure and the
  rules of the four sources below.
* ECMA-35 6th edition (= ISO/IEC 2022:1994): the 8-bit code structure that
  X.690 8.23.5 refers to (designation, locking and single shifts, 8.1 to 8.5).
* ECMA-48 5th edition (= ISO/IEC 6429:1992): control sequence syntax (5.4)
  and the final bytes it allocates (Tables 3 and 4).
* CCITT Rec. T.61 (11/88), which ISO-IR 103 note 3 refers to for the
  diacritical mark combinations (4.1.3.1 and Annex B, Figure B-1).
* ISO/IEC 6937:1994, 8.1, 8.3 and Table 4: the ISO-IR 156 diacritical mark
  combinations and spacing forms. Clause 10.3 identifies registration 156;
  ISO/IEC 2375:2003 1.6 explains that registrations identify the documents
  specifying their rules of use.
* ITU-T T.52 (03/93), 7.2.2 and 8.3: the complete code table for ISO-IR 165.
  It specifies 8444 characters and shows all columns, including the empty
  cells after row 11 cell 32. The registration scan's counts of 8446 and
  128 half-width characters do not agree with this complete table.
-/

namespace Asn1Spec

/-- Octet strings. -/
abbrev Bytes := List UInt8

/-! ## Tags (X.690 8.1.2, X.680 8) -/

/-- The four tag classes (X.680 8.1, X.690 8.1.2.2 Table 1). -/
inductive TagClass where
  | universal
  | application
  | contextSpecific
  | «private»
  deriving DecidableEq, Repr

/-- Bits 8 and 7 of the leading identifier octet, as a number 0 to 3
(X.690 8.1.2.2 a) and Table 1). Also the class order of X.680 8.6 a). -/
def TagClass.bits : TagClass → Nat
  | .universal => 0
  | .application => 1
  | .contextSpecific => 2
  | .private => 3

/-- The class named by bits 8 and 7 (X.690 Table 1). -/
def TagClass.ofBits (n : Nat) : TagClass :=
  match n % 4 with
  | 0 => .universal
  | 1 => .application
  | 2 => .contextSpecific
  | _ => .private

/-- A tag: class and number (X.680 8.1). The number is any natural number
(X.690 8.1.2.4 places no upper limit). -/
structure Tag where
  cls : TagClass
  number : Nat
  deriving DecidableEq, Repr

/-- The universal class tag with number `n` (X.680 8.4 Table 1). -/
def Tag.univ (n : Nat) : Tag := ⟨.universal, n⟩

/-- The canonical tag order of X.680 8.6: universal, then application, then
context-specific, then private; within a class, ascending number. -/
def Tag.lt (a b : Tag) : Prop :=
  a.cls.bits < b.cls.bits ∨ (a.cls = b.cls ∧ a.number < b.number)

/-! ## Numbers in base 128 and base 256 -/

/-- The base-128 digits of `n`, most significant first, with no leading zero
digit (a single zero digit for `n = 0`). -/
def base128 (n : Nat) : List Nat :=
  if n < 128 then [n] else base128 (n / 128) ++ [n % 128]
decreasing_by omega

/-- The base-256 digits of `n`, most significant first, with no leading zero
digit (a single zero digit for `n = 0`). -/
def base256 (n : Nat) : List Nat :=
  if n < 256 then [n] else base256 (n / 256) ++ [n % 256]
decreasing_by omega

/-- Base-128 digits as octets with bit 8 set on every octet but the last
(X.690 8.1.2.4.2 a), 8.19.2). -/
def markContinuation : List Nat → Bytes
  | [] => []
  | [d] => [UInt8.ofNat d]
  | d :: ds => UInt8.ofNat (d + 128) :: markContinuation ds

/-- The unsigned big-endian value of a list of octets. -/
def bigEndian (c : Bytes) : Nat :=
  c.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The value of bits 7 to 1 of a series of octets, bit 7 of the first octet
most significant (X.690 8.1.2.4.2 b), 8.19.2). -/
def base128Value (g : Bytes) : Nat :=
  g.foldl (fun acc b => acc * 128 + b.toNat % 128) 0

/-! ## Identifier and length octets: what an encoder writes -/

/-- The DER identifier octets for a tag and form.
X.690 8.1.2.2 (numbers 0 to 30: one octet), 8.1.2.4 (numbers 31 and up:
leading octet with bits 5 to 1 all one, then the number in base 128 with no
leading zero digit, 8.1.2.4.2 c)), 8.1.2.5 (bit 6 is one exactly for a
constructed encoding). -/
def identifierOctets (t : Tag) (constructed : Bool) : Bytes :=
  let lead := t.cls.bits * 64 + (if constructed then 32 else 0)
  if t.number ≤ 30 then [UInt8.ofNat (lead + t.number)]
  else UInt8.ofNat (lead + 31) :: markContinuation (base128 t.number)

/-- A content length DER can express. X.690 8.1.3.5: the initial octet of the
long form counts the subsequent octets in bits 7 to 1, and the value 11111111
is not used, so at most 126 subsequent octets exist. -/
def LengthEncodable (n : Nat) : Prop := (base256 n).length ≤ 126

/-- The DER length octets for a content length (X.690 10.1: the definite form
in the fewest octets; 8.1.3.4 short form for 0 to 127; 8.1.3.5 long form
otherwise). Only meaningful when `LengthEncodable n`. -/
def lengthOctets (n : Nat) : Bytes :=
  if n ≤ 127 then [UInt8.ofNat n]
  else UInt8.ofNat (128 + (base256 n).length) :: (base256 n).map UInt8.ofNat

/-! ## Errors

X.690 defines no error codes. Each error below names the rule an input breaks. -/

inductive Error where
  /-- The input ends inside the identifier, length or contents octets
  (X.690 8.1.1.1: all components must be present; 8.1.3.3: the length counts
  the contents octets). -/
  | truncated
  /-- High tag number form whose first subsequent octet has bits 7 to 1 all
  zero (X.690 8.1.2.4.2 c)). -/
  | tagNumberNotMinimal
  /-- High tag number form used for a tag number from 0 to 30 (X.690 8.1.2.2
  requires a single identifier octet for those). -/
  | highTagFormForLowNumber
  /-- Indefinite length (X.690 10.1: DER uses the definite form only). -/
  | indefiniteLength
  /-- Long-form initial length octet 11111111 (X.690 8.1.3.5 c)). -/
  | lengthReserved
  /-- Definite length not in the fewest octets (X.690 10.1). -/
  | lengthNotMinimal
  /-- The tag is not one the schema allows at this point. In an open type,
  this includes a universal tag of a type this spec leaves out
  (`leftOutUniversal`). -/
  | unexpectedTag
  /-- Primitive where the type requires constructed, or the reverse
  (X.690 8.1.2.5 with 8.2.1, 8.3.1, 8.8.1, 8.9.1, 8.10.1, 8.11.1, 8.12.1,
  8.14.3, 8.14.4, 8.19.1; and 10.2: string types are primitive in DER). -/
  | wrongForm
  /-- A universal tag X.680 8.4 Table 1 reserves: 0, 15, or 37 and up. -/
  | reservedUniversalTag
  /-- BOOLEAN contents not exactly one octet 00 or FF (X.690 8.2.1, 8.2.2,
  11.1). -/
  | invalidBoolean
  /-- INTEGER or ENUMERATED with no contents octets (X.690 8.3.1, 8.4). -/
  | integerEmpty
  /-- INTEGER or ENUMERATED not in the fewest octets (X.690 8.3.2, 8.4). -/
  | integerNotMinimal
  /-- An ENUMERATED associated integer is not one of the declared values
  (X.680 20.1, 20.2, 20.8; X.690 8.4). -/
  | invalidEnumeratedValue
  /-- NULL with contents octets (X.690 8.8.2). -/
  | nullNotEmpty
  /-- BIT STRING with no initial octet (X.690 8.6.2). -/
  | bitStringEmpty
  /-- BIT STRING initial octet greater than 7 (X.690 8.6.2.2). -/
  | bitStringUnusedTooLarge
  /-- BIT STRING with no subsequent octets and a nonzero initial octet
  (X.690 8.6.2.3). -/
  | bitStringUnusedInEmpty
  /-- BIT STRING unused bits not zero (X.690 11.2.1). -/
  | bitStringPaddingNotZero
  /-- BIT STRING of a type with named bits ending in a 0 bit (X.690 11.2.2). -/
  | bitStringTrailingZero
  /-- OBJECT IDENTIFIER with no contents octets (X.690 8.19.2, 8.19.3: at
  least one subidentifier). -/
  | oidEmpty
  /-- OBJECT IDENTIFIER whose last octet has bit 8 set, so its last
  subidentifier never ends (X.690 8.19.2). -/
  | oidTruncated
  /-- OBJECT IDENTIFIER subidentifier whose leading octet is 80 hex
  (X.690 8.19.2). -/
  | oidSubidentifierNotMinimal
  /-- String contents that are not a valid DER string of their type
  (X.690 8.23, X.680 41; for TeletexString the ISO-IR entries of
  X.680 Table 8). -/
  | invalidString
  /-- UTCTime or GeneralizedTime contents that are not a valid DER time
  (X.680 46.3, 47.3; X.690 11.7, 11.8). -/
  | invalidTime
  /-- A SIZE constraint of the schema is not met (X.680 51.5). -/
  | sizeConstraint
  /-- A component that is neither OPTIONAL nor DEFAULT is absent
  (X.690 8.9.2, 8.11.2). -/
  | missingComponent
  /-- A SET carries two components for the same field (X.690 8.11.2: one
  encoding from each type). -/
  | duplicateComponent
  /-- A component equal to its DEFAULT value is encoded (X.690 11.5). -/
  | defaultValueEncoded
  /-- SET components not in canonical tag order (X.690 10.3, X.680 8.6). -/
  | setNotSorted
  /-- SET OF components not in ascending order of their encodings
  (X.690 11.6). -/
  | setOfNotSorted
  /-- Octets left over: after the last component of a SEQUENCE or SET without
  room for them, after the single inner encoding of an explicit tag
  (X.690 8.14.3), or after the whole message. -/
  | trailingData
  deriving DecidableEq, Repr

/-! ## Reading identifier and length octets (X.690 8.1.2, 8.1.3, 10.1)

These functions read the header the way the clauses describe it, octet by
octet. Each failure names the first rule broken; the header has only one
reading order, since the length cannot be found before the identifier ends. -/

/-- Read the subsequent identifier octets of a high tag number: octets with
bit 8 set continue, the first octet with bit 8 clear is the last
(X.690 8.1.2.4.2 a), b)). -/
def readTagNumber : Bytes → Nat → Except Error (Nat × Bytes)
  | [], _ => .error .truncated
  | b :: rest, acc =>
    let acc' := acc * 128 + b.toNat % 128
    if b.toNat ≥ 128 then readTagNumber rest acc' else .ok (acc', rest)

/-- Read the identifier octets: tag and whether the encoding is constructed. -/
def readIdentifier : Bytes → Except Error (Tag × Bool × Bytes)
  | [] => .error .truncated
  | b :: rest =>
    let cls := TagClass.ofBits (b.toNat / 64)
    let constructed := b.toNat / 32 % 2 == 1
    if b.toNat % 32 < 31 then
      -- X.690 8.1.2.2 c): bits 5 to 1 are the tag number.
      .ok (⟨cls, b.toNat % 32⟩, constructed, rest)
    else
      match rest with
      | [] => .error .truncated
      | s :: _ =>
        -- X.690 8.1.2.4.2 c)
        if s.toNat % 128 = 0 then .error .tagNumberNotMinimal
        else
          match readTagNumber rest 0 with
          | .error e => .error e
          | .ok (n, r) =>
            -- X.690 8.1.2.2: numbers 0 to 30 use the single-octet form.
            if n ≤ 30 then .error .highTagFormForLowNumber
            else .ok (⟨cls, n⟩, constructed, r)

/-- Read the length octets. DER allows only the definite form in the fewest
octets (X.690 10.1). -/
def readLength : Bytes → Except Error (Nat × Bytes)
  | [] => .error .truncated
  | b :: rest =>
    if b.toNat < 128 then .ok (b.toNat, rest)            -- 8.1.3.4 short form
    else if b.toNat = 128 then .error .indefiniteLength   -- 8.1.3.6.1, banned by 10.1
    else if b.toNat = 255 then .error .lengthReserved     -- 8.1.3.5 c)
    else
      let k := b.toNat - 128                              -- 8.1.3.5 b)
      let ds := rest.take k
      if ds.length < k then .error .truncated
      else
        -- 10.1: fewest octets. The long form is needed only for lengths
        -- above 127, and the first subsequent octet must not be zero.
        if (ds.head?.map UInt8.toNat) = some 0 ∨ bigEndian ds < 128 then
          .error .lengthNotMinimal
        else .ok (bigEndian ds, rest.drop k)

/-- A decoded header. -/
structure Header where
  tag : Tag
  constructed : Bool
  length : Nat

/-- Read one TLV: header, then exactly `length` contents octets; return the
header, the contents and the octets after the TLV. -/
def readTlv (b : Bytes) : Except Error (Header × Bytes × Bytes) :=
  match readIdentifier b with
  | .error e => .error e
  | .ok (t, cons, r1) =>
    match readLength r1 with
    | .error e => .error e
    | .ok (len, r2) =>
      let contents := r2.take len
      if contents.length < len then .error .truncated
      else .ok (⟨t, cons, len⟩, contents, r2.drop len)

/-- The tag of the TLV at the start of `b`, when its header reads. -/
def tlvTag? (b : Bytes) : Option Tag :=
  match readTlv b with
  | .ok (h, _, _) => some h.tag
  | .error _ => none

/-- `b` splits into consecutive complete TLVs `ts` (X.690 8.9.2, 8.10.2:
the contents of a constructed encoding are complete encodings one after
another). -/
inductive SplitTlvs : Bytes → List Bytes → Prop where
  | nil : SplitTlvs [] []
  | cons {b t r : Bytes} {h : Header} {c : Bytes} {ts : List Bytes} :
      readTlv b = .ok (h, c, r) → b = t ++ r → SplitTlvs r ts → SplitTlvs b (t :: ts)

/-! ## TLV trees -/

/-- A DER encoding as a tree: a primitive encoding with its contents octets,
or a constructed encoding with the encodings inside it (X.690 8.1.1). -/
inductive Node where
  | prim (tag : Tag) (contents : Bytes)
  | cons (tag : Tag) (children : List Node)

def Node.tag : Node → Tag
  | .prim t _ => t
  | .cons t _ => t

mutual
/-- The octets of a node: identifier, length, contents (X.690 8.1.1.1), with
no end-of-contents octets since the length is definite (8.1.1.2, 8.1.5). -/
def Node.encode : Node → Bytes
  | .prim t c => identifierOctets t false ++ lengthOctets c.length ++ c
  | .cons t cs =>
    let contents := Node.encodeAll cs
    identifierOctets t true ++ lengthOctets contents.length ++ contents
/-- The concatenated encodings of a list of nodes. -/
def Node.encodeAll : List Node → Bytes
  | [] => []
  | n :: ns => Node.encode n ++ Node.encodeAll ns
end

/-- Every length in the tree fits the length octets (X.690 8.1.3.5). -/
inductive LengthsOk : Node → Prop where
  | prim {t : Tag} {c : Bytes} : LengthEncodable c.length → LengthsOk (.prim t c)
  | cons {t : Tag} {cs : List Node} :
      LengthEncodable (Node.encodeAll cs).length → (∀ x, x ∈ cs → LengthsOk x) →
      LengthsOk (.cons t cs)

/-- Implicit tagging: the base encoding with its tag replaced, its form and
contents kept (X.690 8.14.4 a), b)). -/
def Node.retag (t : Tag) : Node → Node
  | .prim _ c => .prim t c
  | .cons _ cs => .cons t cs

/-- X.690 11.6: compare encodings as octet strings, the shorter padded at its
trailing end with zero octets. -/
def padTo (n : Nat) (l : Bytes) : List Nat :=
  l.map UInt8.toNat ++ List.replicate (n - l.length) 0

/-- Lexicographic "less than or equal" on lists of equal length. -/
def lexLe : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexLe as bs)

/-- `x` is not after `y` in the order of X.690 11.6. -/
def PaddedLe (x y : Bytes) : Prop :=
  lexLe (padTo (max x.length y.length) x) (padTo (max x.length y.length) y)

/-! ## Values -/

/-- The restricted character string types in scope, with their universal tag
numbers (X.680 8.4 Table 1, 41 Table 8). -/
inductive StringKind where
  | utf8
  | numeric
  | printable
  | teletex
  | ia5
  | visible
  | universal
  | bmp
  deriving DecidableEq, Repr

def StringKind.tagNumber : StringKind → Nat
  | .utf8 => 12
  | .numeric => 18
  | .printable => 19
  | .teletex => 20
  | .ia5 => 22
  | .visible => 26
  | .universal => 28
  | .bmp => 30

/-- A UTCTime value in the only form DER allows (X.690 11.8):
YYMMDDhhmmss in coordinated universal time. -/
structure UtcTime where
  /-- The two low-order digits of the year (X.680 47.3 a)). -/
  year2 : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving DecidableEq, Repr

/-- The four-digit year a UTCTime denotes in X.509: 50 to 99 mean 1950 to
1999, 00 to 49 mean 2000 to 2049 (RFC 5280 4.1.2.5.1). X.680 47.3 gives only
the two low-order digits; this rule is what X.509 adds. -/
def UtcTime.fullYear (t : UtcTime) : Nat :=
  if t.year2 ≥ 50 then 1900 + t.year2 else 2000 + t.year2

/-- A GeneralizedTime value in the only form DER allows (X.690 11.7):
YYYYMMDDhhmmss, an optional fraction of a second, in coordinated universal
time. -/
structure GenTime where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  /-- The decimal digits after the decimal point, most significant first;
  empty when there is no fraction. -/
  fraction : List Nat
  deriving DecidableEq, Repr

/-- Decoded values. -/
inductive Value where
  | boolean (b : Bool)
  | integer (i : Int)
  | enumerated (i : Int)
  /-- The bits, leading bit first (X.690 8.6.2.1). -/
  | bitString (bits : List Bool)
  | octetString (octets : Bytes)
  | null
  /-- The object identifier components (arcs), first arc first. -/
  | oid (arcs : List Nat)
  /-- The characters as numbers: ISO/IEC 10646 code points for UTF8String,
  BMPString and UniversalString, the octet values (which for NumericString,
  PrintableString, IA5String and VisibleString are the ISO 646 / ASCII code
  points, X.690 8.23.4, 8.23.5, Table 3). Not used for TeletexString, whose
  values are `teletex`. -/
  | string (kind : StringKind) (chars : List Nat)
  /-- A TeletexString value: its characters in order. -/
  | teletex (chars : List Charsets.Iso2022.Elem)
  | utcTime (t : UtcTime)
  | generalizedTime (t : GenTime)
  /-- An open type value: one complete encoding (X.690 8.15). -/
  | openType (n : Node)
  /-- A SEQUENCE: one entry per listed component in order; then the
  encodings of extension additions this schema does not list, in order. An
  OPTIONAL component that is absent is `none`. A DEFAULT component always has
  a value (X.680 25.1: when absent, its value is the default), so its entry is
  `some`; `none` is not a value for it. -/
  | sequence (fields : List (Option Value)) (extensions : List Node)
  | sequenceOf (items : List Value)
  /-- A SET: one entry per listed component in the schema's order, with the
  same convention for OPTIONAL and DEFAULT components as `sequence`. -/
  | set (fields : List (Option Value))
  /-- A SET OF. The order of items carries no meaning (X.690 8.12.3). -/
  | setOf (items : List Value)
  /-- A CHOICE: the index of the chosen alternative and its value. -/
  | choice (index : Nat) (v : Value)
  /-- A value of a tagged type. -/
  | tagged (v : Value)

/-! ## Schemas -/

/-- A SIZE constraint: a minimum and an optional maximum (X.680 51.5). -/
structure SizeRange where
  min : Nat
  max : Option Nat

/-- No SIZE constraint. -/
def SizeRange.any : SizeRange := ⟨0, none⟩

def SizeRange.Contains (r : SizeRange) (n : Nat) : Prop :=
  r.min ≤ n ∧ ∀ m, r.max = some m → n ≤ m

inductive TagMode where
  | explicit
  | implicit
  deriving DecidableEq, Repr

/-- How a SEQUENCE or SET component may be absent (X.680 25.1). -/
inductive Presence where
  | required
  | optional
  | default (v : Value)

/-- ASN.1 types in scope. -/
inductive Schema where
  | boolean
  | integer
  /-- The distinct associated integers of the enumeration (X.680 20). -/
  | enumerated (values : List Int)
  /-- `namedBits` is true for a BIT STRING type with a named bit list, the case
  X.680 22.7 and X.690 11.2.2 refer to. The size counts bits. -/
  | bitString (namedBits : Bool) (size : SizeRange)
  /-- The size counts octets. -/
  | octetString (size : SizeRange)
  | null
  | oid
  /-- The size counts characters. -/
  | string (kind : StringKind) (size : SizeRange)
  | utcTime
  | generalizedTime
  /-- An open field with its assigned type resolved by the enclosing format
  (for example from an object identifier). X.690 8.15 requires the encoding
  of that type, including its DER restrictions. -/
  | openType (assigned : Schema)
  /-- SEQUENCE; `extensible` is true when the type has an extension marker
  after the listed components (X.680 25). -/
  | sequence (fields : List (Schema × Presence)) (extensible : Bool)
  | sequenceOf (item : Schema) (size : SizeRange)
  | set (fields : List (Schema × Presence))
  | setOf (item : Schema) (size : SizeRange)
  | choice (alternatives : List Schema)
  | tagged (tag : Tag) (mode : TagMode) (inner : Schema)

/-- The sender's complete schema: preserve every listed component and its
presence, recursively resolve its type, and disable opaque extension tails.
X.690 8.9.2 and 8.9.3 encode the specified SEQUENCE components in order;
X.680 25 and 52 permit a sender's schema to list its extension additions.
An extension marker does not change the encoding of those listed values.
X.690 8.15 requires open fields to use their assigned types, also closed
here. DEFAULT values are preserved; `EncoderCorrect` requires this closed
schema to be well formed, so unresolved defaults cannot be emitted. -/
def Schema.closed : Schema → Schema
  | .openType s => .openType s.closed
  | .sequence fs _ => .sequence (fs.map (fun f => (f.1.closed, f.2))) false
  | .sequenceOf s sz => .sequenceOf s.closed sz
  | .set fs => .set (fs.map (fun f => (f.1.closed, f.2)))
  | .setOf s sz => .setOf s.closed sz
  | .choice alts => .choice (alts.map Schema.closed)
  | .tagged t m s => .tagged t m s.closed
  | s => s
termination_by s => sizeOf s
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | simp_wf
      have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      cases ‹Schema × Presence›
      simp_all only [Prod.mk.sizeOf_spec]
      omega

/-! ## Primitive types: valid contents and their values -/

/-- The primitive universal types in scope. -/
inductive PrimKind where
  | boolean
  | integer
  | enumerated
  | bitString (namedBits : Bool)
  | octetString
  | null
  | oid
  | string (k : StringKind)
  | utcTime
  | generalizedTime

/-- Universal tag numbers (X.680 8.4 Table 1). -/
def PrimKind.tagNumber : PrimKind → Nat
  | .boolean => 1
  | .integer => 2
  | .bitString _ => 3
  | .octetString => 4
  | .null => 5
  | .oid => 6
  | .enumerated => 10
  | .string k => k.tagNumber
  | .utcTime => 23
  | .generalizedTime => 24

/-- The primitive kind of a universal tag number, for reading an open type.
A BIT STRING of unknown type is read without the named-bit rule, since a type
without named bits accepts every encoding a type with them accepts. -/
def PrimKind.ofUniversal : Nat → Option PrimKind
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

def Schema.primKind : Schema → Option PrimKind
  | .boolean => some .boolean
  | .integer => some .integer
  | .enumerated _ => some .enumerated
  | .bitString nb _ => some (.bitString nb)
  | .octetString _ => some .octetString
  | .null => some .null
  | .oid => some .oid
  | .string k _ => some (.string k)
  | .utcTime => some .utcTime
  | .generalizedTime => some .generalizedTime
  | _ => none

/-- X.690 8.3.1 and 8.3.2: at least one octet; with more than one, the first
octet and bit 8 of the second are neither all ones nor all zeros. -/
def IntegerContentOk (c : Bytes) : Prop :=
  c ≠ [] ∧
  ∀ a b rest, c = a :: b :: rest →
    ¬ (a.toNat = 0xFF ∧ b.toNat ≥ 0x80) ∧ ¬ (a.toNat = 0 ∧ b.toNat < 0x80)

/-- X.690 8.3.3: the contents as a two's complement binary number. -/
def twosComplement (c : Bytes) : Int :=
  match c with
  | [] => 0
  | a :: _ =>
    (bigEndian c : Int) - (if a.toNat ≥ 128 then (2 : Int) ^ (8 * c.length) else 0)

/-- Bits 8 to 1 of an octet, bit 8 first. -/
def octetBits (b : UInt8) : List Bool :=
  [7, 6, 5, 4, 3, 2, 1, 0].map (fun i => b.toNat / 2 ^ i % 2 == 1)

/-- BIT STRING contents (X.690 8.6.2, 11.2):
* an initial octet, then zero or more subsequent octets (8.6.2);
* the initial octet counts the unused bits of the final octet, 0 to 7
  (8.6.2.2), and is zero when there are no subsequent octets (8.6.2.3);
* the unused bits are zero (11.2.1);
* the bits are the subsequent octets' bits, bit 8 first, without the unused
  bits (8.6.2.1);
* for a type with named bits, the last bit is 1 (11.2.2: trailing 0 bits are
  removed before encoding, so the empty value is the initial octet 0 alone). -/
def BitStringContent (namedBits : Bool) (c : Bytes) (bits : List Bool) : Prop :=
  ∃ u rest, c = u :: rest ∧ u.toNat ≤ 7 ∧ (rest = [] → u.toNat = 0) ∧
    (∀ last, rest.getLast? = some last → last.toNat % 2 ^ u.toNat = 0) ∧
    bits = (rest.flatMap octetBits).take (8 * rest.length - u.toNat) ∧
    (namedBits = true → ∀ l, bits.getLast? = some l → l = true)

/-- One subidentifier's octets (X.690 8.19.2): bit 8 is zero on the last
octet and one on every other, and the leading octet is not 80 hex (fewest
octets). -/
def SubidGroup (g : Bytes) : Prop :=
  ∃ init last, g = init ++ [last] ∧ last.toNat < 128 ∧
    (∀ x, x ∈ init → x.toNat ≥ 128) ∧ (∀ h, g.head? = some h → h.toNat ≠ 0x80)

/-- The first two arcs from the first subidentifier (X.690 8.19.4: the first
subidentifier is X*40 + Y; X.680 32 and X.660: the first arc is 0, 1 or 2, and
the second arc is below 40 when the first is 0 or 1). -/
def firstArcs (v : Nat) : List Nat :=
  if v < 40 then [0, v] else if v < 80 then [1, v - 40] else [2, v - 80]

/-- OBJECT IDENTIFIER contents (X.690 8.19.2 to 8.19.5): one or more
subidentifiers concatenated; the first gives the first two arcs, each later
one is the next arc. -/
def OidContent (c : Bytes) (arcs : List Nat) : Prop :=
  ∃ g gs, c = (g :: gs).flatten ∧ (∀ x, x ∈ g :: gs → SubidGroup x) ∧
    arcs = firstArcs (base128Value g) ++ gs.map base128Value

/-- The UTF-8 octets of a scalar value in the smallest number of octets
(X.690 8.23.10; ISO/IEC 10646 Annex D, the same form as RFC 3629 3). -/
def utf8Encode (ch : Nat) : List Nat :=
  if ch < 0x80 then [ch]
  else if ch < 0x800 then [0xC0 + ch / 64, 0x80 + ch % 64]
  else if ch < 0x10000 then [0xE0 + ch / 4096, 0x80 + ch / 64 % 64, 0x80 + ch % 64]
  else [0xF0 + ch / 262144, 0x80 + ch / 4096 % 64, 0x80 + ch / 64 % 64, 0x80 + ch % 64]

/-- ISO/IEC 2022 13.1 (ECMA-35): an escape sequence consists of ESC,
zero or more intermediate octets 02/00 to 02/15, and a final octet 03/00
to 07/14. A lone ESC character is not an escape sequence. ISO-IR 1 NULL
permits insertion or removal anywhere, so NUL fill cannot hide a sequence. -/
def NoEscapeSequence (chars : List Nat) : Prop :=
  ¬ ∃ pre intermediates final post,
    chars.filter (· ≠ 0) = pre ++ [0x1B] ++ intermediates ++ [final] ++ post ∧
    (∀ i, i ∈ intermediates → 0x20 ≤ i ∧ i ≤ 0x2F) ∧
    0x30 ≤ final ∧ final ≤ 0x7E

/-- The ISO/IEC 6429 representations of a C1 control function
(ECMA-48 5.3), padded to UCS characters by ISO/IEC 10646:2003 15. -/
def C1Representation (ch : Nat) (chars : List Nat) : Prop :=
  chars = [ch] ∨ chars = [0x1B, ch - 0x40]

/-- A command-string octet, also the octet following SCI
(ECMA-48 5.6 and 8.3.109). -/
def IsCommandOctet (ch : Nat) : Prop :=
  (0x08 ≤ ch ∧ ch ≤ 0x0D) ∨ (0x20 ≤ ch ∧ ch ≤ 0x7E)

/-- C0 and C1 control syntax for BMPString and UniversalString.
X.690 8.23.9 permits ISO/IEC 6429 controls but excludes ISO/IEC 2022
designation, identification, announcer and shift functions. ESC is permitted
as part of a C1 representation; it is not itself a forbidden character.
ECMA-48 5.3 to 5.6 supply the control and control-string syntax. The
unallocated C1 positions 80, 81, 84 and 99 are not controls (Table 2b).
The CSI syntax excludes IUCS, whose intermediate is SPACE and final is
06/13 (ISO/IEC 10646:2003 16.3), as required by X.690 8.23.9 e).
Control-string payload octets are data, not independently invoked controls.
ECMA-48 9 also permits command-string octets A0 to FE as equivalents of
20 to 7E; their values remain distinct characters of the ASN.1 string. -/
inductive UcsControlContent : List Nat → Prop where
  | empty : UcsControlContent []
  | character {ch rest} :
      ((ch < 0x20 ∧ ch ≠ 0x0E ∧ ch ≠ 0x0F ∧ ch ≠ 0x1B) ∨
        (0x20 ≤ ch ∧ ch < 0x80) ∨ 0xA0 ≤ ch) →
      UcsControlContent rest → UcsControlContent (ch :: rest)
  | escapeCharacter {rest} :
      (¬ ∃ intermediates final post,
        rest.filter (· ≠ 0) = intermediates ++ [final] ++ post ∧
        (∀ i, i ∈ intermediates → 0x20 ≤ i ∧ i ≤ 0x2F) ∧
        0x30 ≤ final ∧ final ≤ 0x7E) →
      UcsControlContent rest → UcsControlContent (0x1B :: rest)
  | control {ch repr rest} :
      ((0x82 ≤ ch ∧ ch ≤ 0x83) ∨ (0x85 ≤ ch ∧ ch ≤ 0x8D) ∨
        (0x91 ≤ ch ∧ ch ≤ 0x97) ∨ ch = 0x9C) →
      C1Representation ch repr → UcsControlContent rest →
      UcsControlContent (repr ++ rest)
  | sequence {repr params intermediates final rest} :
      C1Representation 0x9B repr →
      Charsets.Iso2022.csiSyntax params intermediates final = true →
      UcsControlContent rest →
      UcsControlContent (repr ++ params ++ intermediates ++ [final] ++ rest)
  | single {repr ch rest} :
      C1Representation 0x9A repr → IsCommandOctet ch →
      UcsControlContent rest → UcsControlContent (repr ++ [ch] ++ rest)
  | command {ch repr payload terminator rest} :
      (ch = 0x90 ∨ ch = 0x9D ∨ ch = 0x9E ∨ ch = 0x9F) →
      C1Representation ch repr →
      (∀ p, p ∈ payload → IsCommandOctet p ∨ (0xA0 ≤ p ∧ p ≤ 0xFE)) →
      C1Representation 0x9C terminator → UcsControlContent rest →
      UcsControlContent (repr ++ payload ++ terminator ++ rest)
  | string {repr payload terminator rest} :
      C1Representation 0x98 repr →
      (∀ p, p ∈ payload → p < 0x100 ∧ p ≠ 0x98 ∧ p ≠ 0x9C) →
      (¬ ∃ pre post, payload.filter (· ≠ 0) = pre ++ [0x1B, 0x58] ++ post) →
      (¬ ∃ pre post, payload.filter (· ≠ 0) = pre ++ [0x1B, 0x5C] ++ post) →
      C1Representation 0x9C terminator → UcsControlContent rest →
      UcsControlContent (repr ++ payload ++ terminator ++ rest)
  /-- ECMA-48 8.3.88 permits NUL fill within the data stream. The
  character is preserved in the ASN.1 value, including within a sequence. -/
  | fill {pre post} : UcsControlContent (pre ++ post) →
      UcsControlContent (pre ++ [0] ++ post)

/-- Contents of each restricted string type and the characters they carry.
All are primitive in DER (X.690 10.2). The repertoires are those of the
`Charsets` package: the tables of X.680 41, and for UniversalString and
BMPString the code positions ISO/IEC 10646:2003 allocates (`Charsets.IsUcs`;
X.680 41.6, 41.7 and ISO/IEC 10646:2003 7 b)). An allocated position is a
scalar value and is not one of the permanently reserved positions
(`Charsets.IsUcs.scalar`).

UTF8String has the repertoire of UniversalString. X.680 41.16: "UTF8String
is synonymous with UniversalString at the abstract level and can be used
wherever UniversalString is used". X.680 clause 2: "This Recommendation |
International Standard is based on ISO/IEC 10646:2003 and the Unicode
standard version 3.2.0:2002. It cannot be applied using later versions of
these two standards." So a UTF8String holds the code positions ISO/IEC
10646:2003 allocates (`Charsets.IsUcs`), which are scalar values
(`Charsets.IsUcs.scalar`), in the UTF-8 of RFC 3629. -/
def StringContent : StringKind → Bytes → List Nat → Prop
  -- X.690 8.23.10: ISO/IEC 10646 Annex D in the fewest octets, with no
  -- announcers or escape sequences. Unlike 8.23.9, this clause does not
  -- prescribe ISO/IEC 6429 as the control set. ISO/IEC 10646:2003 15 also
  -- permits similarly structured standards; codepoint values alone do not
  -- select the meaning or grammar of such control functions.
  | .utf8, c, chars =>
    c.map UInt8.toNat = chars.flatMap utf8Encode ∧
    (∀ ch, ch ∈ chars → Charsets.IsUcs ch) ∧ NoEscapeSequence chars
  -- X.680 41.2 Table 9: digits and SPACE; X.690 8.23.4: coded as in
  -- VisibleString; Table 3: no escape sequences.
  | .numeric, c, chars =>
    chars = c.map UInt8.toNat ∧ ∀ ch, ch ∈ chars → Charsets.IsNumeric ch
  -- X.680 41.4 Table 10; X.690 8.23.4; Table 3: no escape sequences.
  | .printable, c, chars =>
    chars = c.map UInt8.toNat ∧ ∀ ch, ch ∈ chars → Charsets.IsPrintable ch
  -- TeletexString values are not lists of numbers; see `TeletexContent`.
  | .teletex, _, _ => False
  -- X.680 41 Table 8: registrations 1 and 6, SPACE and DELETE, so 00 to 7F;
  -- X.690 Table 3: explicit escape sequences not allowed.
  | .ia5, c, chars =>
    chars = c.map UInt8.toNat ∧ (∀ ch, ch ∈ chars → Charsets.IsIa5 ch) ∧ NoEscapeSequence chars
  -- X.680 41 Table 8: registration 6 and SPACE, so 20 to 7E; Table 3.
  | .visible, c, chars =>
    chars = c.map UInt8.toNat ∧ ∀ ch, ch ∈ chars → Charsets.IsVisible ch
  -- X.690 8.23.7: four-octet canonical form, no added signature, 8.23.9.
  -- FEFF, including at the start, is a character (ISO/IEC 10646:2003 H).
  | .universal, c, chars =>
    c.map UInt8.toNat =
      chars.flatMap (fun ch => [ch / 16777216, ch / 65536 % 256, ch / 256 % 256, ch % 256]) ∧
    (∀ ch, ch ∈ chars → Charsets.IsUcs ch) ∧
    UcsControlContent chars
  -- X.690 8.23.8: two-octet BMP form, no signature, 8.23.9; X.680 41.15.
  | .bmp, c, chars =>
    c.map UInt8.toNat = chars.flatMap (fun ch => [ch / 256, ch % 256]) ∧
    (∀ ch, ch ∈ chars → Charsets.IsBmp ch) ∧
    UcsControlContent chars

/-! ## TeletexString contents (X.690 8.23.5, 11.4)

X.690 8.23.5: the octets ISO/IEC 2022 specifies for an 8-bit environment,
using the escape sequences and codings of the registrations that define the
type. X.680 41 Table 8 lists them: 6, 87, 102, 103, 106, 107, 126, 144, 150,
153, 156, 164, 165, 168, SPACE and DELETE. The code structure, the entries,
their cells and the reader are in `Charsets.Iso2022`, which the X.509 and
private key specifications use too:
* `Charsets.Iso2022.held` has every entry that defines the type, and
  `Charsets.Iso2022.teletex` the type's row of X.680 Table 8 and X.690
  Table 3 (102 as G0, 106 as C0, 107 as C1);
* `Charsets.Iso2022.read` reads the octets (X.690 8.23.5.1 to 8.23.5.4);
* `Charsets.Iso2022.combining` is the T.61 and ISO/IEC 6937 combination
  rules that ISO-IR 103 and 156 refer to;
* `Charsets.Iso2022.derCoding` is the one coding X.690 11.4 and 7.4 leave.
-/

/-- TeletexString contents `c` code the characters `chars` in DER
(`Charsets.Iso2022.Der`):
* they read as a valid coding of `chars` from the initial state of Table 3
  (X.690 8.23.5);
* `chars` meet the T.61 and ISO/IEC 6937 combination rules referenced by
  ISO-IR 103 and 156;
* `c` is exactly the coding X.690 11.4 and 7.4 leave. -/
def TeletexContent (c : Bytes) (chars : List Charsets.Iso2022.Elem) : Prop :=
  Charsets.Iso2022.Der Charsets.Iso2022.held Charsets.Iso2022.teletex (c.map UInt8.toNat) chars

/-- Two decimal digits as characters. -/
def digits2 (n : Nat) : List Nat := [0x30 + n / 10 % 10, 0x30 + n % 10]

/-- Four decimal digits as characters. -/
def digits4 (n : Nat) : List Nat :=
  [0x30 + n / 1000 % 10, 0x30 + n / 100 % 10, 0x30 + n / 10 % 10, 0x30 + n % 10]

/-- Gregorian leap years (ISO 8601, which X.680 46.3 and 47 follow). -/
def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeap y then 29 else 28
  | _ => 0

/-- A calendar date (X.680 46.2, 47.2 a)). -/
def ValidDate (y m d : Nat) : Prop := 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m

/-- UTCTime contents in DER: exactly YYMMDDhhmmssZ.
X.680 47.3: two-digit year, month 01 to 12, day of month, hour 00 to 23,
minutes 00 to 59, seconds 00 to 59, then Z or an offset.
X.690 11.8.1: ends in Z. 11.8.2: seconds present. 11.8.3: midnight is
000000 of the next day (hour 24 is not used).
The day must exist in its month; the year's century, which decides
29 February, is RFC 5280's (`UtcTime.fullYear`). -/
def UtcTimeContent (c : Bytes) (t : UtcTime) : Prop :=
  c.map UInt8.toNat =
    digits2 t.year2 ++ digits2 t.month ++ digits2 t.day ++
    digits2 t.hour ++ digits2 t.minute ++ digits2 t.second ++ [0x5A] ∧
  t.year2 < 100 ∧ ValidDate t.fullYear t.month t.day ∧
  t.hour < 24 ∧ t.minute < 60 ∧ t.second < 60

/-- GeneralizedTime contents in DER: YYYYMMDDhhmmss, then optionally a full
stop and fraction digits, then Z.
X.680 46.3: ISO 8601 basic format date and time of day; midnight at the end
of a day is excluded (46.2 a)).
X.690 11.7.1: ends in Z. 11.7.2: seconds present. 11.7.3: no trailing zeros
in the fraction, and no decimal point when the fraction is zero. 11.7.4: the
decimal point is a full stop. 11.7.5: midnight is 000000.
Seconds run 00 to 59, and 60 is allowed for a positive leap second, which
ISO 8601 4.2.1 permits and which ITU-R TF.460-6 Annex 1 2.2 places at
23:59:60 UTC at the end of a month. -/
def GenTimeContent (c : Bytes) (t : GenTime) : Prop :=
  c.map UInt8.toNat =
    digits4 t.year ++ digits2 t.month ++ digits2 t.day ++
    digits2 t.hour ++ digits2 t.minute ++ digits2 t.second ++
    (if t.fraction = [] then [] else 0x2E :: t.fraction.map (· + 0x30)) ++ [0x5A] ∧
  t.year < 10000 ∧ ValidDate t.year t.month t.day ∧
  t.hour < 24 ∧ t.minute < 60 ∧
  (t.second < 60 ∨ (t.second = 60 ∧ t.hour = 23 ∧ t.minute = 59 ∧
    t.day = daysInMonth t.year t.month)) ∧
  (∀ d, d ∈ t.fraction → d < 10) ∧ t.fraction.getLast? ≠ some 0

/-- The contents octets `c` of a primitive DER encoding of kind `k` denote
`v`. Exactly the contents for which some `v` exists are valid. -/
def PrimDecodes : PrimKind → Bytes → Value → Prop
  -- X.690 8.2.1: one octet; 8.2.2: FALSE is 00; 11.1: TRUE is FF.
  | .boolean, c, v => (c = [0x00] ∧ v = .boolean false) ∨ (c = [0xFF] ∧ v = .boolean true)
  | .integer, c, v => IntegerContentOk c ∧ v = .integer (twosComplement c)
  -- X.690 8.4: the encoding of the associated integer.
  | .enumerated, c, v => IntegerContentOk c ∧ v = .enumerated (twosComplement c)
  | .bitString nb, c, v => ∃ bits, BitStringContent nb c bits ∧ v = .bitString bits
  -- X.690 8.7.2: the contents are the octets.
  | .octetString, c, v => v = .octetString c
  -- X.690 8.8.2: no contents octets.
  | .null, c, v => c = [] ∧ v = .null
  | .oid, c, v => ∃ arcs, OidContent c arcs ∧ v = .oid arcs
  | .string .teletex, c, v => ∃ chars, TeletexContent c chars ∧ v = .teletex chars
  | .string k, c, v => ∃ chars, StringContent k c chars ∧ v = .string k chars
  | .utcTime, c, v => ∃ t, UtcTimeContent c t ∧ v = .utcTime t
  | .generalizedTime, c, v => ∃ t, GenTimeContent c t ∧ v = .generalizedTime t

/-- The rule invalid contents `c` of kind `k` break, named by `e`. When
several rules are broken, each of their errors fits. -/
def PrimError : PrimKind → Bytes → Error → Prop
  | .boolean, _, e => e = .invalidBoolean
  | .integer, c, e => (c = [] ∧ e = .integerEmpty) ∨ (c ≠ [] ∧ e = .integerNotMinimal)
  | .enumerated, c, e => (c = [] ∧ e = .integerEmpty) ∨ (c ≠ [] ∧ e = .integerNotMinimal)
  | .bitString nb, c, e =>
    (c = [] ∧ e = .bitStringEmpty) ∨
    (∃ u rest, c = u :: rest ∧
      ((u.toNat > 7 ∧ e = .bitStringUnusedTooLarge) ∨
       (rest = [] ∧ u.toNat ≠ 0 ∧ e = .bitStringUnusedInEmpty) ∨
       (∃ last, rest.getLast? = some last ∧ u.toNat ≤ 7 ∧ last.toNat % 2 ^ u.toNat ≠ 0 ∧
         e = .bitStringPaddingNotZero) ∨
       (nb = true ∧ u.toNat ≤ 7 ∧
         ((rest.flatMap octetBits).take (8 * rest.length - u.toNat)).getLast? = some false ∧
         e = .bitStringTrailingZero)))
  | .octetString, _, _ => False
  | .null, _, e => e = .nullNotEmpty
  | .oid, c, e =>
    (c = [] ∧ e = .oidEmpty) ∨
    (∃ last, c.getLast? = some last ∧ last.toNat ≥ 128 ∧ e = .oidTruncated) ∨
    -- a subidentifier starts at the first octet or after an octet with
    -- bit 8 clear
    (∃ i x, c[i]? = some x ∧ x.toNat = 0x80 ∧
      (i = 0 ∨ ∃ p, c[i - 1]? = some p ∧ p.toNat < 128) ∧
      e = .oidSubidentifierNotMinimal)
  | .string _, _, e => e = .invalidString
  | .utcTime, _, e => e = .invalidTime
  | .generalizedTime, _, e => e = .invalidTime

/-- The SIZE constraint of a schema holds for a value (X.680 51.5.4: bits,
octets, characters). For a BIT STRING with named bits the constraint is
checked on the value the decoder delivers, not on the transmitted bits; see
`Enc.namedBits`. A control function with parameters in a TeletexString is
one character, whatever its parameter string (51.5.4 NOTE; ISO/IEC 6429
4.2.24), so values that are the same (`SameValue.teletex`) have the same
size. -/
def Schema.SizeOk : Schema → Value → Prop
  | .bitString _ sz, .bitString bits => sz.Contains bits.length
  | .octetString sz, .octetString o => sz.Contains o.length
  | .string .teletex sz, .teletex chars => sz.Contains chars.length
  | .string _ sz, .string _ chars => sz.Contains chars.length
  | _, _ => True

/-- ENUMERATED values belong to the declared enumeration. This is part of
the base type (X.680 20), not an optional subtype constraint. -/
def Schema.ValueOk : Schema → Value → Prop
  | .enumerated values, .enumerated i => i ∈ values
  | .enumerated _, _ => False
  | _, _ => True

/-- A schema is a BIT STRING type with named bits. -/
def Schema.IsNamedBits : Schema → Prop
  | .bitString true _ => True
  | _ => False

/-! ## Tags of a schema -/

/-- `t` is an outermost tag a value of `s` can have (X.680 8.6, 31; for a
CHOICE, the tag of the chosen alternative, X.690 8.1.2.6; an open type can
have any tag, X.690 8.15). -/
inductive HasTag : Schema → Tag → Prop where
  | prim {s : Schema} {k : PrimKind} : s.primKind = some k → HasTag s (Tag.univ k.tagNumber)
  | openType {s : Schema} {t : Tag} : HasTag (.openType s) t
  | sequence {fs : List (Schema × Presence)} {ext : Bool} : HasTag (.sequence fs ext) (Tag.univ 16)
  | sequenceOf {s : Schema} {sz : SizeRange} : HasTag (.sequenceOf s sz) (Tag.univ 16)
  | set {fs : List (Schema × Presence)} : HasTag (.set fs) (Tag.univ 17)
  | setOf {s : Schema} {sz : SizeRange} : HasTag (.setOf s sz) (Tag.univ 17)
  | choice {alts : List Schema} {a : Schema} {t : Tag} :
      a ∈ alts → HasTag a t → HasTag (.choice alts) t
  | tagged {t : Tag} {m : TagMode} {s : Schema} : HasTag (.tagged t m s) t

/-- Two schemas share no outermost tag. -/
def TagsDisjoint (a b : Schema) : Prop := ∀ t, HasTag a t → ¬ HasTag b t

/-! ## Unknown extension envelopes

An open field's assigned type is part of its schema, and `Enc.openType`
checks that type's complete DER rules (X.690 8.15). The enclosing format
resolves the assigned type, for example using an object identifier.

Unknown SEQUENCE extension additions have no assigned schema available.
`OpenValid` checks only the rules their tags reveal: universal primitive
contents, recursively framed constructed contents, and either SET or SET OF
ordering for universal tag 17. Other classes can denote implicitly tagged
OCTET STRING or SEQUENCE, so their hidden type's primitive rules, component
defaults, named-bit rules and constraints cannot be checked from bytes alone.
This envelope check does not certify DER for the actual unknown type.
Universal types outside the stated scope are rejected. -/

/-- Universal tags of the types this spec leaves out (X.680 8.4 Table 1):
ObjectDescriptor 7, EXTERNAL and INSTANCE OF 8, REAL 9, EMBEDDED PDV 11,
RELATIVE-OID 13, TIME 14, VideotexString 21, GraphicString 25,
GeneralString 27, CHARACTER STRING 29, DATE 31, TIME-OF-DAY 32, DATE-TIME 33,
DURATION 34, OID-IRI 35 and RELATIVE-OID-IRI 36. -/
def leftOutUniversal : List Nat :=
  [7, 8, 9, 11, 13, 14, 21, 25, 27, 29, 31, 32, 33, 34, 35, 36]

/-- X.680 8.4 Table 1: universal 0 is reserved for the encoding rules, 15 for
future editions, 37 and up for addenda. -/
def ReservedUniversal (n : Nat) : Prop := n = 0 ∨ n = 15 ∨ n ≥ 37

/-- Components of a universal SET of unknown type: in the order of X.690 11.6
(a SET OF) or in strictly ascending canonical tag order (a SET, X.690 10.3;
X.680 27.3 makes the tags distinct). -/
def SetOrderAnyType (cs : List Node) : Prop :=
  cs.Pairwise (fun a b => PaddedLe a.encode b.encode) ∨
  cs.Pairwise (fun a b => Tag.lt a.tag b.tag)

/-- An unknown extension envelope satisfying the rules visible in its tags.
Known open fields use their assigned schema instead. -/
inductive OpenValid : Node → Prop where
  | univPrim {n : Nat} {k : PrimKind} {c : Bytes} {v : Value} :
      PrimKind.ofUniversal n = some k → PrimDecodes k c v → OpenValid (.prim (Tag.univ n) c)
  | sequence {cs : List Node} :
      (∀ x, x ∈ cs → OpenValid x) → OpenValid (.cons (Tag.univ 16) cs)
  | set {cs : List Node} :
      (∀ x, x ∈ cs → OpenValid x) → SetOrderAnyType cs → OpenValid (.cons (Tag.univ 17) cs)
  | otherPrim {t : Tag} {c : Bytes} : t.cls ≠ .universal → OpenValid (.prim t c)
  | otherCons {t : Tag} {cs : List Node} :
      t.cls ≠ .universal → (∀ x, x ∈ cs → OpenValid x) → OpenValid (.cons t cs)

/-! ## Encoding: values to TLV trees

`Enc s v n` checks the DER rules of every assigned type in `s`. Unknown
SEQUENCE additions satisfy only `OpenValid`, the visible envelope rules.
The sender's `Encodes` relation closes those opaque tails recursively.
For fully assigned values DER permits no alternative encoding (X.690 7.4).
Several `Value` terms can denote one abstract value
(`SameValue`): SET OF items in any order (X.690 8.12.3), a named-bit BIT
STRING with any number of trailing 0 bits (X.680 22.7), a DEFAULT
component given as any of its default's terms, and a TeletexString whose
control functions are spelled in different ways (ISO/IEC 6429 5.4.2). For
the last, each term has its own encoding; see "Control functions with
parameters in a TeletexString" at the top of this file. -/

mutual

/-- `SameValue s v w`: `v` and `w` are the same abstract value of `s`, though
the `Value` terms may differ. X.690 11.5 compares a component with its
DEFAULT value as abstract values, and two `Value` terms denote the same
abstract value when:
* they are a BIT STRING of a type with named bits that differ only in
  trailing 0 bits (X.680 22.7);
* they are SET OF values whose items match in some order (X.690 8.12.3: the
  order of SET OF items carries no meaning);
* they are TeletexString values with the same characters in the same order,
  where control sequences that represent one control function with the
  same parameter values are the same character (X.680 3.8.2; ISO/IEC 6429
  4.2.24, 5.4.2; `Charsets.Iso2022.SameString`);
* their parts are the same, component by component (including a DEFAULT
  component, which always has a value). -/
inductive SameValue : Schema → Value → Value → Prop where
  | refl {s : Schema} {v : Value} : SameValue s v v
  | namedBits {sz : SizeRange} {b : List Bool} {i j : Nat} :
      SameValue (.bitString true sz) (.bitString (b ++ List.replicate i false))
        (.bitString (b ++ List.replicate j false))
  | teletex {sz : SizeRange} {a b : List Charsets.Iso2022.Elem} :
      Charsets.Iso2022.SameString a b →
      SameValue (.string .teletex sz) (.teletex a) (.teletex b)
  | sequence {fs : List (Schema × Presence)} {ext : Bool} {vs ws : List (Option Value)}
      {xs : List Node} :
      SameFields fs vs ws → SameValue (.sequence fs ext) (.sequence vs xs) (.sequence ws xs)
  | set {fs : List (Schema × Presence)} {vs ws : List (Option Value)} :
      SameFields fs vs ws → SameValue (.set fs) (.set vs) (.set ws)
  | sequenceOf {s : Schema} {sz : SizeRange} {vs ws : List Value} :
      SameItems s vs ws → SameValue (.sequenceOf s sz) (.sequenceOf vs) (.sequenceOf ws)
  | setOf {s : Schema} {sz : SizeRange} {vs us ws : List Value} :
      SameItems s vs us → us.Perm ws → SameValue (.setOf s sz) (.setOf vs) (.setOf ws)
  | choice {alts : List Schema} {i : Nat} {a : Schema} {v w : Value} :
      alts[i]? = some a → SameValue a v w → SameValue (.choice alts) (.choice i v) (.choice i w)
  | tagged {t : Tag} {m : TagMode} {s : Schema} {v w : Value} :
      SameValue s v w → SameValue (.tagged t m s) (.tagged v) (.tagged w)

/-- Component lists that are the same field by field. -/
inductive SameFields : List (Schema × Presence) → List (Option Value) → List (Option Value) →
    Prop where
  | nil : SameFields [] [] []
  | none {s : Schema} {p : Presence} {fs : List (Schema × Presence)}
      {vs ws : List (Option Value)} :
      SameFields fs vs ws → SameFields ((s, p) :: fs) (none :: vs) (none :: ws)
  | some {s : Schema} {p : Presence} {fs : List (Schema × Presence)}
      {v w : Value} {vs ws : List (Option Value)} :
      SameValue s v w → SameFields fs vs ws → SameFields ((s, p) :: fs) (some v :: vs) (some w :: ws)

/-- Item lists that are the same item by item, in this order. -/
inductive SameItems : Schema → List Value → List Value → Prop where
  | nil {s : Schema} : SameItems s [] []
  | cons {s : Schema} {v w : Value} {vs ws : List Value} :
      SameValue s v w → SameItems s vs ws → SameItems s (v :: vs) (w :: ws)

end

/-- Field `j` of `vs` is not encoded: an absent OPTIONAL component, or a
DEFAULT component whose value is the default (X.690 11.5). -/
def NotEncodedAt (fs : List (Schema × Presence)) (vs : List (Option Value)) (j : Nat) : Prop :=
  vs[j]? = some none ∨ vs[j]? = none ∨
  ∃ s d v, fs[j]? = some (s, .default d) ∧ vs[j]? = some (some v) ∧ SameValue s v d

/-- The fields at index `i` and after are all left out of the encoding. -/
def AbsentFrom (fs : List (Schema × Presence)) (vs : List (Option Value)) (i : Nat) : Prop :=
  ∀ j, i ≤ j → NotEncodedAt fs vs j

mutual

inductive Enc : Schema → Value → Node → Prop where
  /-- Primitive types: a primitive encoding of the universal tag whose
  contents denote the value (X.690 8.2 to 8.8, 8.19, 8.23, 8.25, 10.2,
  11.1, 11.2, 11.7, 11.8), within the SIZE constraint. -/
  | prim {s : Schema} {k : PrimKind} {c : Bytes} {v : Value} :
      s.primKind = some k → ¬ s.IsNamedBits → PrimDecodes k c v → s.SizeOk v → s.ValueOk v →
      Enc s v (.prim (Tag.univ k.tagNumber) c)
  /-- A BIT STRING with named bits. X.690 11.2.2: the encoder removes every
  trailing 0 bit, so `c` carries `bits`, which do not end in 0. X.680 22.7
  lets encoding rules add or remove trailing 0 bits, and X.690 11.2.2 NOTE 1
  says that under a SIZE constraint the decoder delivers a value that meets
  the constraint and differs from the transmitted one only in trailing 0
  bits. So the value is `bits` followed by `k` zero bits, and the SIZE
  constraint applies to that value. -/
  | namedBits {sz : SizeRange} {c : Bytes} {bits : List Bool} {k : Nat} :
      BitStringContent true c bits → sz.Contains (bits.length + k) →
      Enc (.bitString true sz) (.bitString (bits ++ List.replicate k false)) (.prim (Tag.univ 3) c)
  /-- X.690 8.15: the complete encoding of the value. -/
  | openType {s : Schema} {v : Value} {n : Node} :
      Enc s v n → Enc (.openType s) (.openType n) n
  /-- X.690 8.9: constructed, universal 16; the components in schema order
  (8.9.2, 8.9.3), then the extension additions this schema does not list.
  Unlisted additions appear only when the type has an extension marker
  (X.680 25, 52), are complete encodings, and the first of them does not
  carry a tag of a listed component that is left out of the encoding from
  that point on (it would be read as that component). -/
  | sequence {fs : List (Schema × Presence)} {ext : Bool} {vs : List (Option Value)}
      {xs ns : List Node} :
      EncFields fs vs ns →
      (ext = false → xs = []) →
      (∀ x, x ∈ xs → OpenValid x) →
      (∀ x rest, xs = x :: rest → ∀ i f, fs[i]? = some f → AbsentFrom fs vs i →
        ¬ HasTag f.1 x.tag) →
      Enc (.sequence fs ext) (.sequence vs xs) (.cons (Tag.univ 16) (ns ++ xs))
  /-- X.690 8.10: constructed, universal 16, items in order. -/
  | sequenceOf {s : Schema} {sz : SizeRange} {items : List Value} {ns : List Node} :
      EncItems s items ns → sz.Contains items.length →
      Enc (.sequenceOf s sz) (.sequenceOf items) (.cons (Tag.univ 16) ns)
  /-- X.690 8.11 and 10.3: constructed, universal 17, the present components
  in canonical tag order (X.680 8.6). -/
  | set {fs : List (Schema × Presence)} {vs : List (Option Value)} {ns ordered : List Node} :
      EncFields fs vs ns → ordered.Perm ns →
      ordered.Pairwise (fun a b => Tag.lt a.tag b.tag) →
      Enc (.set fs) (.set vs) (.cons (Tag.univ 17) ordered)
  /-- X.690 8.12 and 11.6: constructed, universal 17, the item encodings in
  ascending order as padded octet strings. -/
  | setOf {s : Schema} {sz : SizeRange} {items : List Value} {ns ordered : List Node} :
      EncItems s items ns → sz.Contains items.length → ordered.Perm ns →
      ordered.Pairwise (fun a b => PaddedLe a.encode b.encode) →
      Enc (.setOf s sz) (.setOf items) (.cons (Tag.univ 17) ordered)
  /-- X.690 8.13: the encoding of the chosen alternative. -/
  | choice {alts : List Schema} {i : Nat} {a : Schema} {v : Value} {n : Node} :
      alts[i]? = some a → Enc a v n → Enc (.choice alts) (.choice i v) n
  /-- X.690 8.14.3: explicit tagging; constructed, the contents are the
  complete base encoding. -/
  | explicit {t : Tag} {s : Schema} {v : Value} {n : Node} :
      Enc s v n → Enc (.tagged t .explicit s) (.tagged v) (.cons t [n])
  /-- X.690 8.14.4: implicit tagging; the base encoding with the tag
  replaced, same form and contents. -/
  | implicit {t : Tag} {s : Schema} {v : Value} {n : Node} :
      Enc s v n → Enc (.tagged t .implicit s) (.tagged v) (n.retag t)

/-- The listed components of a SEQUENCE or SET (X.690 8.9.2, 8.9.3, 8.11.2,
8.11.3, 11.5):
* a component with a value is encoded, unless it is a DEFAULT component
  whose value is the default as an abstract value (`SameValue`), which DER
  never encodes (11.5);
* an absent OPTIONAL component is not encoded;
* a DEFAULT component always has a value (X.680 25.1), so it has no `none`
  case, and a required component is never absent. -/
inductive EncFields : List (Schema × Presence) → List (Option Value) → List Node → Prop where
  | nil : EncFields [] [] []
  | present {s : Schema} {p : Presence} {v : Value} {n : Node}
      {fs : List (Schema × Presence)} {vs : List (Option Value)} {ns : List Node} :
      Enc s v n → (∀ d, p = .default d → ¬ SameValue s v d) → EncFields fs vs ns →
      EncFields ((s, p) :: fs) (some v :: vs) (n :: ns)
  | absent {s : Schema}
      {fs : List (Schema × Presence)} {vs : List (Option Value)} {ns : List Node} :
      EncFields fs vs ns → EncFields ((s, .optional) :: fs) (none :: vs) ns
  /-- X.690 11.5 omits the default; 11.2.2 NOTE 1 and X.680 51.5 still
  require the delivered representative to satisfy its type's constraints. -/
  | defaultOmitted {s : Schema} {d v : Value} {n : Node}
      {fs : List (Schema × Presence)} {vs : List (Option Value)} {ns : List Node} :
      SameValue s v d → Enc s v n → EncFields fs vs ns →
      EncFields ((s, .default d) :: fs) (some v :: vs) ns

/-- Items of a SEQUENCE OF or SET OF, each encoded. -/
inductive EncItems : Schema → List Value → List Node → Prop where
  | nil {s : Schema} : EncItems s [] []
  | cons {s : Schema} {v : Value} {n : Node} {vs : List Value} {ns : List Node} :
      Enc s v n → EncItems s vs ns → EncItems s (v :: vs) (n :: ns)

end

/-! ## Decoding -/

/-- Receiver acceptance of exactly `b`: assigned types meet DER and unknown
extension additions meet `OpenValid`. -/
def Decodes (s : Schema) (b : Bytes) (v : Value) : Prop :=
  ∃ n, Enc s v n ∧ LengthsOk n ∧ n.encode = b

/-- Strict sender encoding, with every component's type assigned. X.690
8.9.2, 8.11.2 and 8.15 require the component and assigned-type encodings;
clauses 10 and 11 make them DER. Opaque receiver extensions cannot serve as
evidence for a sender's encoding. -/
def Encodes (s : Schema) (v : Value) (b : Bytes) : Prop :=
  Decodes s.closed b v

/-- Receiver acceptance of a prefix denoting `v`, followed by `rest`, with
the same unknown-extension envelope guarantee as `Decodes`. -/
def DecodesPrefix (s : Schema) (b : Bytes) (v : Value) (rest : Bytes) : Prop :=
  ∃ n, Enc s v n ∧ LengthsOk n ∧ b = n.encode ++ rest

/-- `b` starts with an unknown extension envelope `n`, followed by `rest`. -/
def OpenPrefix (b : Bytes) (n : Node) (rest : Bytes) : Prop :=
  OpenValid n ∧ LengthsOk n ∧ b = n.encode ++ rest

/-- `b` meets receiver acceptance, including the limited envelope guarantee
for unknown additions. -/
def Valid (s : Schema) (b : Bytes) : Prop := ∃ v, Decodes s b v

/-! ## Rejection: which errors fit an invalid input

`Fails s b e`: reading one value of schema `s` from the start of `b` breaks
the rule named by `e`. The relation follows the reading order a decoder must
use (header before contents; a SEQUENCE's components left to right), and
allows every error that names a rule the input breaks at a point where the
reading reaches. -/

mutual

inductive Fails : Schema → Bytes → Error → Prop where
  /-- The header does not read (X.690 8.1.2, 8.1.3, 10.1). -/
  | header {s : Schema} {b : Bytes} {e : Error} : readTlv b = .error e → Fails s b e
  /-- The tag is not one the schema allows. -/
  | tag {s : Schema} {b c r : Bytes} {h : Header} :
      readTlv b = .ok (h, c, r) → ¬ HasTag s h.tag → Fails s b .unexpectedTag
  /-- The contents are wrong for the schema. -/
  | content {s : Schema} {b c r : Bytes} {h : Header} {e : Error} :
      readTlv b = .ok (h, c, r) → HasTag s h.tag → ContentFails s h c e → Fails s b e

/-- The contents `c` under header `h` (whose tag the schema allows) are wrong. -/
inductive ContentFails : Schema → Header → Bytes → Error → Prop where
  | primForm {s : Schema} {k : PrimKind} {h : Header} {c : Bytes} :
      s.primKind = some k → h.constructed = true → ContentFails s h c .wrongForm
  | primContent {s : Schema} {k : PrimKind} {h : Header} {c : Bytes} {e : Error} :
      s.primKind = some k → h.constructed = false → (¬ ∃ v, PrimDecodes k c v) →
      PrimError k c e → ContentFails s h c e
  | primSize {s : Schema} {k : PrimKind} {h : Header} {c : Bytes} {v : Value} :
      s.primKind = some k → ¬ s.IsNamedBits → h.constructed = false → PrimDecodes k c v →
      ¬ s.SizeOk v → ContentFails s h c .sizeConstraint
  | enumeratedValue {values : List Int} {h : Header} {c : Bytes} {i : Int} :
      h.constructed = false → PrimDecodes .enumerated c (.enumerated i) → i ∉ values →
      ContentFails (.enumerated values) h c .invalidEnumeratedValue
  /-- A BIT STRING with named bits fails its SIZE constraint only when no
  number of added trailing 0 bits meets it (X.690 11.2.2 NOTE 1; see
  `Enc.namedBits`). -/
  | primSizeNamed {sz : SizeRange} {h : Header} {c : Bytes} {bits : List Bool} :
      h.constructed = false → BitStringContent true c bits →
      (¬ ∃ k, sz.Contains (bits.length + k)) →
      ContentFails (.bitString true sz) h c .sizeConstraint
  | openTypeTag {s : Schema} {h : Header} {c : Bytes} :
      ¬ HasTag s h.tag → ContentFails (.openType s) h c .unexpectedTag
  | openType {s : Schema} {h : Header} {c : Bytes} {e : Error} :
      HasTag s h.tag → ContentFails s h c e → ContentFails (.openType s) h c e
  | sequenceForm {fs : List (Schema × Presence)} {ext : Bool} {h : Header} {c : Bytes} :
      h.constructed = false → ContentFails (.sequence fs ext) h c .wrongForm
  | sequence {fs : List (Schema × Presence)} {ext : Bool} {h : Header} {c : Bytes} {e : Error} :
      h.constructed = true → FieldsFail fs ext c e → ContentFails (.sequence fs ext) h c e
  | sequenceOfForm {s : Schema} {sz : SizeRange} {h : Header} {c : Bytes} :
      h.constructed = false → ContentFails (.sequenceOf s sz) h c .wrongForm
  | sequenceOfItem {s : Schema} {sz : SizeRange} {h : Header} {c : Bytes} {e : Error} :
      h.constructed = true → ItemsFail s c e → ContentFails (.sequenceOf s sz) h c e
  | sequenceOfSize {s : Schema} {sz : SizeRange} {h : Header} {c : Bytes} {items : List Value} :
      h.constructed = true → ItemsDecode s c items → ¬ sz.Contains items.length →
      ContentFails (.sequenceOf s sz) h c .sizeConstraint
  | setForm {fs : List (Schema × Presence)} {h : Header} {c : Bytes} :
      h.constructed = false → ContentFails (.set fs) h c .wrongForm
  | set {fs : List (Schema × Presence)} {h : Header} {c : Bytes} {e : Error} :
      h.constructed = true → SetFails fs c e → ContentFails (.set fs) h c e
  | setOfForm {s : Schema} {sz : SizeRange} {h : Header} {c : Bytes} :
      h.constructed = false → ContentFails (.setOf s sz) h c .wrongForm
  | setOfItem {s : Schema} {sz : SizeRange} {h : Header} {c : Bytes} {e : Error} :
      h.constructed = true → ItemsFail s c e → ContentFails (.setOf s sz) h c e
  | setOfSize {s : Schema} {sz : SizeRange} {h : Header} {c : Bytes} {items : List Value} :
      h.constructed = true → ItemsDecode s c items → ¬ sz.Contains items.length →
      ContentFails (.setOf s sz) h c .sizeConstraint
  /-- X.690 11.6. -/
  | setOfOrder {s : Schema} {sz : SizeRange} {h : Header} {c : Bytes} {items : List Value}
      {ts : List Bytes} :
      h.constructed = true → ItemsDecode s c items → SplitTlvs c ts →
      ¬ ts.Pairwise PaddedLe → ContentFails (.setOf s sz) h c .setOfNotSorted
  /-- The alternative whose tag was read has wrong contents. -/
  | choice {alts : List Schema} {a : Schema} {h : Header} {c : Bytes} {e : Error} :
      a ∈ alts → HasTag a h.tag → ContentFails a h c e → ContentFails (.choice alts) h c e
  /-- X.690 8.14.3: an explicit tag is constructed. -/
  | explicitForm {t : Tag} {s : Schema} {h : Header} {c : Bytes} :
      h.constructed = false → ContentFails (.tagged t .explicit s) h c .wrongForm
  | explicitInner {t : Tag} {s : Schema} {h : Header} {c : Bytes} {e : Error} :
      h.constructed = true → Fails s c e → ContentFails (.tagged t .explicit s) h c e
  /-- X.690 8.14.3: the contents are exactly one complete base encoding. -/
  | explicitTrailing {t : Tag} {s : Schema} {h : Header} {c r : Bytes} {v : Value} :
      h.constructed = true → DecodesPrefix s c v r → r ≠ [] →
      ContentFails (.tagged t .explicit s) h c .trailingData
  /-- X.690 8.14.4: the contents and form are those of the base type, read
  as if they carried the base type's tag. -/
  | implicit {t t' : Tag} {s : Schema} {h : Header} {c : Bytes} {e : Error} :
      HasTag s t' → ContentFails s { h with tag := t' } c e →
      ContentFails (.tagged t .implicit s) h c e

/-- Reading the listed components of a SEQUENCE from `c`, left to right, as
X.690 8.9.2 and 8.9.3 lay them out: a component whose tag matches is read; an
OPTIONAL or DEFAULT component whose tag does not match is absent. -/
inductive FieldsFail : List (Schema × Presence) → Bool → Bytes → Error → Prop where
  /-- Octets after the last component of a type without an extension marker. -/
  | trailing {c : Bytes} : c ≠ [] → FieldsFail [] false c .trailingData
  /-- After the listed components of an extensible type, the rest must be
  complete encodings. -/
  | extension {c : Bytes} {e : Error} : OpenListFails c e → FieldsFail [] true c e
  | missingAtEnd {s : Schema} {fs : List (Schema × Presence)} {ext : Bool} :
      FieldsFail ((s, .required) :: fs) ext [] .missingComponent
  | absentAtEnd {s : Schema} {p : Presence} {fs : List (Schema × Presence)} {ext : Bool}
      {e : Error} :
      (∀ q, p = q → q ≠ .required) → FieldsFail fs ext [] e →
      FieldsFail ((s, p) :: fs) ext [] e
  | childHeader {f : Schema × Presence} {fs : List (Schema × Presence)} {ext : Bool}
      {c : Bytes} {e : Error} :
      c ≠ [] → readTlv c = .error e → FieldsFail (f :: fs) ext c e
  | childFails {s : Schema} {p : Presence} {fs : List (Schema × Presence)} {ext : Bool}
      {c c' r : Bytes} {h : Header} {e : Error} :
      readTlv c = .ok (h, c', r) → HasTag s h.tag → Fails s c e →
      FieldsFail ((s, p) :: fs) ext c e
  /-- X.690 11.5: the component encodes its default value. -/
  | childDefault {s : Schema} {fs : List (Schema × Presence)} {ext : Bool}
      {c c' r r' : Bytes} {h : Header} {d v : Value} :
      readTlv c = .ok (h, c', r) → HasTag s h.tag → DecodesPrefix s c v r' →
      SameValue s v d → FieldsFail ((s, .default d) :: fs) ext c .defaultValueEncoded
  | next {s : Schema} {p : Presence} {fs : List (Schema × Presence)} {ext : Bool}
      {c c' r r' : Bytes} {h : Header} {v : Value} {e : Error} :
      readTlv c = .ok (h, c', r) → HasTag s h.tag → DecodesPrefix s c v r' →
      (∀ d, p = .default d → ¬ SameValue s v d) → FieldsFail fs ext r' e →
      FieldsFail ((s, p) :: fs) ext c e
  | skip {s : Schema} {p : Presence} {fs : List (Schema × Presence)} {ext : Bool}
      {c c' r : Bytes} {h : Header} {e : Error} :
      readTlv c = .ok (h, c', r) → ¬ HasTag s h.tag → (∀ q, p = q → q ≠ .required) →
      FieldsFail fs ext c e → FieldsFail ((s, p) :: fs) ext c e
  /-- A required component whose tag does not match: the component is
  missing, or equally the tag is unexpected. -/
  | missing {s : Schema} {fs : List (Schema × Presence)} {ext : Bool}
      {c c' r : Bytes} {h : Header} {e : Error} :
      readTlv c = .ok (h, c', r) → ¬ HasTag s h.tag →
      (e = .missingComponent ∨ e = .unexpectedTag) →
      FieldsFail ((s, .required) :: fs) ext c e

/-- Reading the components of a SET from `c` (X.690 8.11, 10.3, 11.5;
X.680 27.3). -/
inductive SetFails : List (Schema × Presence) → Bytes → Error → Prop where
  | split {fs : List (Schema × Presence)} {c : Bytes} {e : Error} :
      SplitFails c e → SetFails fs c e
  | unknown {fs : List (Schema × Presence)} {c t : Bytes} {ts : List Bytes} {tg : Tag} :
      SplitTlvs c ts → t ∈ ts → tlvTag? t = some tg → (∀ f, f ∈ fs → ¬ HasTag f.1 tg) →
      SetFails fs c .unexpectedTag
  | child {fs : List (Schema × Presence)} {f : Schema × Presence} {c t : Bytes}
      {ts : List Bytes} {tg : Tag} {e : Error} :
      SplitTlvs c ts → t ∈ ts → tlvTag? t = some tg → f ∈ fs → HasTag f.1 tg →
      Fails f.1 t e → SetFails fs c e
  | duplicate {fs : List (Schema × Presence)} {f : Schema × Presence} {c : Bytes}
      {ts : List Bytes} {i j : Nat} {ti tj : Bytes} {gi gj : Tag} :
      SplitTlvs c ts → i ≠ j → ts[i]? = some ti → ts[j]? = some tj →
      tlvTag? ti = some gi → tlvTag? tj = some gj → f ∈ fs → HasTag f.1 gi → HasTag f.1 gj →
      SetFails fs c .duplicateComponent
  | missing {fs : List (Schema × Presence)} {s : Schema} {c : Bytes} {ts : List Bytes} :
      SplitTlvs c ts → (s, Presence.required) ∈ fs →
      (∀ t tg, t ∈ ts → tlvTag? t = some tg → ¬ HasTag s tg) →
      SetFails fs c .missingComponent
  | default {fs : List (Schema × Presence)} {s : Schema} {d v : Value} {c t : Bytes}
      {ts : List Bytes} :
      SplitTlvs c ts → t ∈ ts → (s, Presence.default d) ∈ fs → Decodes s t v →
      SameValue s v d → SetFails fs c .defaultValueEncoded
  | order {fs : List (Schema × Presence)} {c : Bytes} {ts : List Bytes} {tgs : List Tag} :
      SplitTlvs c ts → ts.map tlvTag? = tgs.map some →
      ¬ tgs.Pairwise Tag.lt → SetFails fs c .setNotSorted

/-- Splitting `c` into consecutive TLVs hits a header error. Empty contents
finish a component list successfully (X.690 8.11.2 and 8.11.3). -/
inductive SplitFails : Bytes → Error → Prop where
  | here {c : Bytes} {e : Error} : c ≠ [] → readTlv c = .error e → SplitFails c e
  | next {c c' r : Bytes} {h : Header} {e : Error} :
      readTlv c = .ok (h, c', r) → SplitFails r e → SplitFails c e

/-- Reading the items of a SEQUENCE OF or SET OF from `c`. -/
inductive ItemsFail : Schema → Bytes → Error → Prop where
  | here {s : Schema} {c : Bytes} {e : Error} : c ≠ [] → Fails s c e → ItemsFail s c e
  | next {s : Schema} {c r : Bytes} {v : Value} {e : Error} :
      DecodesPrefix s c v r → ItemsFail s r e → ItemsFail s c e

/-- One open type encoding at the start of `b` is invalid. -/
inductive OpenFails : Bytes → Error → Prop where
  | header {b : Bytes} {e : Error} : readTlv b = .error e → OpenFails b e
  | content {b c r : Bytes} {h : Header} {e : Error} :
      readTlv b = .ok (h, c, r) → OpenContentFails h c e → OpenFails b e

/-- The contents under header `h` are not valid for any type with that tag
(see `OpenValid`). -/
inductive OpenContentFails : Header → Bytes → Error → Prop where
  | reserved {h : Header} {c : Bytes} :
      h.tag.cls = .universal → ReservedUniversal h.tag.number →
      OpenContentFails h c .reservedUniversalTag
  /-- A universal tag of a type this spec leaves out (see the header). -/
  | leftOut {h : Header} {c : Bytes} :
      h.tag.cls = .universal → h.tag.number ∈ leftOutUniversal →
      OpenContentFails h c .unexpectedTag
  /-- A universal type whose DER encoding is primitive, sent constructed. -/
  | univConstructed {h : Header} {c : Bytes} :
      h.tag.cls = .universal → h.constructed = true →
      (PrimKind.ofUniversal h.tag.number).isSome →
      OpenContentFails h c .wrongForm
  /-- A universal type whose encoding is constructed, sent primitive. -/
  | univPrimitive {h : Header} {c : Bytes} :
      h.tag.cls = .universal → h.constructed = false →
      (h.tag.number = 16 ∨ h.tag.number = 17) →
      OpenContentFails h c .wrongForm
  | univContent {h : Header} {c : Bytes} {k : PrimKind} {e : Error} :
      h.tag.cls = .universal → h.constructed = false →
      PrimKind.ofUniversal h.tag.number = some k → (¬ ∃ v, PrimDecodes k c v) →
      PrimError k c e → OpenContentFails h c e
  /-- An inner encoding of a constructed encoding is invalid. -/
  | children {h : Header} {c : Bytes} {e : Error} :
      h.constructed = true → OpenListFails c e → OpenContentFails h c e
  | setOrder {h : Header} {c : Bytes} {ns : List Node} :
      h.tag = Tag.univ 17 → h.constructed = true → OpenListDecodes c ns →
      ¬ SetOrderAnyType ns → OpenContentFails h c .setNotSorted

/-- A list of consecutive open type encodings in `c` has an invalid one. -/
inductive OpenListFails : Bytes → Error → Prop where
  | here {c : Bytes} {e : Error} : c ≠ [] → OpenFails c e → OpenListFails c e
  | next {c r : Bytes} {n : Node} {e : Error} :
      OpenPrefix c n r → OpenListFails r e → OpenListFails c e

/-- `c` is exactly the valid open type encodings `ns`, one after another. -/
inductive OpenListDecodes : Bytes → List Node → Prop where
  | nil : OpenListDecodes [] []
  | cons {c r : Bytes} {n : Node} {ns : List Node} :
      OpenPrefix c n r → OpenListDecodes r ns → OpenListDecodes c (n :: ns)

/-- `c` is exactly the encodings of `items` of schema `s`, one after another. -/
inductive ItemsDecode : Schema → Bytes → List Value → Prop where
  | nil {s : Schema} : ItemsDecode s [] []
  | cons {s : Schema} {c r : Bytes} {v : Value} {vs : List Value} :
      DecodesPrefix s c v r → ItemsDecode s r vs → ItemsDecode s c (v :: vs)

end

/-- A whole message `b` of schema `s` is rejected with error `e`: its single
value fails, or a valid value is followed by more octets. -/
def MessageFails (s : Schema) (b : Bytes) (e : Error) : Prop :=
  Fails s b e ∨ (e = .trailingData ∧ ∃ v r, DecodesPrefix s b v r ∧ r ≠ [])

/-! ## Well-formed schemas (X.680)

The rules ASN.1 places on type definitions so that every encoding has one
reading. A decoder is judged only on well-formed schemas. -/

/-- X.680 25.6.1: in a run of consecutive OPTIONAL or DEFAULT components,
those components and the component right after the run have distinct tags. -/
def SeqTagsDistinct (fs : List (Schema × Presence)) : Prop :=
  ∀ (i j : Nat) (a b : Schema × Presence), i < j → fs[i]? = some a → fs[j]? = some b →
    (∀ (k : Nat) (f : Schema × Presence), i ≤ k → k < j → fs[k]? = some f →
      ∀ q, f.2 = q → q ≠ Presence.required) →
    TagsDisjoint a.1 b.1

/-- Components of a SET or alternatives of a CHOICE have distinct tags
(X.680 27.3, 29.3). -/
def PairwiseTagsDisjoint (ss : List Schema) : Prop :=
  ∀ (i j : Nat) (a b : Schema), i ≠ j → ss[i]? = some a → ss[j]? = some b → TagsDisjoint a b

/-- X.680 52.7.3: only an open type, directly or in an untagged CHOICE,
matches the conceptual tag at an extension insertion point. -/
inductive HasExtensionTag : Schema → Prop where
  | openType {s : Schema} : HasExtensionTag (.openType s)
  | choice {alts : List Schema} {a : Schema} :
      a ∈ alts → HasExtensionTag a → HasExtensionTag (.choice alts)

/-- X.680 25.6.1 and 52.7.1 to 52.7.4: the trailing OPTIONAL or DEFAULT
components must have tags distinct from the conceptual extension element. -/
def SeqExtensionTagsDistinct (fs : List (Schema × Presence)) : Prop :=
  ∀ (i : Nat) (f : Schema × Presence), fs[i]? = some f →
    (∀ (j : Nat) (g : Schema × Presence), i ≤ j → fs[j]? = some g →
      g.2 ≠ Presence.required) → ¬ HasExtensionTag f.1

/-- A schema is an untagged CHOICE or an untagged open type. -/
def Schema.IsChoiceOrOpen : Schema → Prop
  | .choice _ => True
  | .openType _ => True
  | _ => False

/-- A SIZE subtype has at least one value (X.680 49.7, 51.5.3). -/
def SizeRange.Nonempty (sz : SizeRange) : Prop := sz.Contains sz.min

/-- Primitive type declarations have nonempty SIZE ranges and nonempty,
distinct ENUMERATED associated integers (X.680 20.1, 20.2, 49.7). -/
def Schema.PrimTypeOk : Schema → Prop
  | .enumerated values => values ≠ [] ∧ values.Nodup
  | .bitString _ sz | .octetString sz | .string _ sz => sz.Nonempty
  | _ => True

inductive WellFormed : Schema → Prop where
  | prim {s : Schema} {k : PrimKind} : s.primKind = some k → s.PrimTypeOk → WellFormed s
  | openType {s : Schema} : WellFormed s → WellFormed (.openType s)
  | sequence {fs : List (Schema × Presence)} {ext : Bool} :
      (∀ f, f ∈ fs → WellFormed f.1) → SeqTagsDistinct fs →
      (ext = true → SeqExtensionTagsDistinct fs) →
      -- a DEFAULT value is a value of the component's type (X.680 25.1)
      (∀ s d, (s, Presence.default d) ∈ fs → ∃ n, Enc s d n ∧ LengthsOk n) →
      WellFormed (.sequence fs ext)
  | sequenceOf {s : Schema} {sz : SizeRange} :
      WellFormed s → sz.Nonempty → WellFormed (.sequenceOf s sz)
  | set {fs : List (Schema × Presence)} :
      (∀ f, f ∈ fs → WellFormed f.1) → PairwiseTagsDisjoint (fs.map Prod.fst) →
      (∀ s d, (s, Presence.default d) ∈ fs → ∃ n, Enc s d n ∧ LengthsOk n) →
      WellFormed (.set fs)
  | setOf {s : Schema} {sz : SizeRange} :
      WellFormed s → sz.Nonempty → WellFormed (.setOf s sz)
  | choice {alts : List Schema} :
      alts ≠ [] → (∀ a, a ∈ alts → WellFormed a) → PairwiseTagsDisjoint alts →
      WellFormed (.choice alts)
  /-- X.680 31.2.5 reserves UNIVERSAL for standard-defined types, represented
  by the corresponding schema constructors. X.680 31.2.9 forbids IMPLICIT
  on an untagged CHOICE or open type. -/
  | tagged {t : Tag} {m : TagMode} {s : Schema} :
      WellFormed s → t.cls ≠ .universal → (m = .implicit → ¬ s.IsChoiceOrOpen) →
      WellFormed (.tagged t m s)

/-! ## What an implementation must do -/

/-- A decoder meets receiver acceptance for every well-formed schema and
input: results satisfy `Decodes`, all accepted inputs produce a value, and
errors identify broken rules. Unknown additions carry the `OpenValid`
envelope guarantee, not a claim about their actual hidden types. -/
def DecoderCorrect (dec : Schema → Bytes → Except Error Value) : Prop :=
  ∀ s, WellFormed s → ∀ b,
    (∀ v, dec s b = .ok v → Decodes s b v) ∧
    ((∃ v, Decodes s b v) → ∃ v, dec s b = .ok v) ∧
    (∀ e, dec s b = .error e → MessageFails s b e)

/-- An encoder emits strict DER under a complete, well-formed sender schema
(X.690 8.9.2, 8.11.2, 8.15, 10 and 11). Every successful output requires
the recursively closed schema to be well formed, including its DEFAULT
values. For such a schema it produces an encoding whenever one exists.
A sender lists every addition it emits among the component schemas; opaque
receiver additions are not valid encoder input. -/
def EncoderCorrect (enc : Schema → Value → Option Bytes) : Prop :=
  ∀ s, WellFormed s → ∀ v,
    (∀ b, enc s v = some b → WellFormed s.closed ∧ Encodes s v b) ∧
    (WellFormed s.closed → (∃ b, Encodes s v b) → ∃ b, enc s v = some b)

/-! ## Boundary examples -/

/-- An extensible type can be encoded when all its emitted fields are known. -/
example : Encodes (.sequence [] true) (.sequence [] []) [0x30, 0] := by
  refine ⟨.cons (Tag.univ 16) [], ?_, ?_, rfl⟩
  · simp only [Schema.closed, List.map_nil]
    refine Enc.sequence EncFields.nil ?_ ?_ ?_ <;> simp
  · exact LengthsOk.cons (by simp [LengthEncodable, Node.encodeAll, base256]) (by simp)

/-- Strict sender encoding cannot forward an opaque extension tail. -/
example {fs : List (Schema × Presence)} {ext : Bool} {vs : List (Option Value)}
    {xs : List Node} {b : Bytes}
    (h : Encodes (.sequence fs ext) (.sequence vs xs) b) : xs = [] := by
  obtain ⟨n, hn, _, _⟩ := h
  simp only [Schema.closed] at hn
  cases hn with
  | prim hk _ _ _ _ => simp [Schema.primKind] at hk
  | sequence _ hx _ _ => exact hx rfl

/-- End of constructed contents is not a truncated child header. -/
example (e : Error) : ¬ SplitFails [] e := by
  intro h
  cases h with
  | here hn _ => exact hn rfl
  | next hr _ => simp [readTlv, readIdentifier] at hr

/-- An omitted default still denotes a value of its component type. -/
example {s : Schema} {d v : Value}
    (h : EncFields [(s, .default d)] [some v] []) : ∃ n, Enc s v n := by
  cases h with
  | defaultOmitted _ hv _ => exact ⟨_, hv⟩

/-- Resolving an open field to BOOLEAN preserves the DER TRUE rule. -/
example : ¬ Enc (.openType .boolean) (.openType (.prim (Tag.univ 1) [1]))
    (.prim (Tag.univ 1) [1]) := by
  have booleanContents : ∀ v n, Enc .boolean v n → n ≠ .prim (Tag.univ 1) [1] := by
    intro v n h
    cases h with
    | prim hk _ hp _ _ =>
      simp [Schema.primKind] at hk
      cases hk
      intro he
      cases he
      simp [PrimDecodes] at hp
  have assigned : ∀ v n, Enc (.openType .boolean) v n → ∃ w, Enc .boolean w n := by
    intro v n h
    cases h with
    | prim hk _ _ _ _ => simp [Schema.primKind] at hk
    | openType hv => exact ⟨_, hv⟩
  intro h
  obtain ⟨w, hw⟩ := assigned _ _ h
  exact booleanContents w _ hw rfl

/-- A well-encoded integer does not create a new enumeration member. -/
example {n : Node} : ¬ Enc (.enumerated [0, 1]) (.enumerated 2) n := by
  intro h
  cases h with
  | prim _ _ _ _ hv => simp [Schema.ValueOk] at hv

/-- User tags cannot claim a reserved universal identifier. -/
example : ¬ WellFormed (.tagged (Tag.univ 0) .implicit .integer) := by
  intro h
  cases h with
  | prim hk _ => simp [Schema.primKind] at hk
  | tagged _ ht _ => exact ht rfl

/-- T.61 3.3.3.4: SHS without a parameter value (`9B 20 4B`) and with
parameter value 0 (`9B 30 20 4B`) are the same TeletexString value, of SIZE
1, and each is a DER encoding. No clause of X.690, X.680, ISO/IEC 6429 or
T.61 leaves only one of them. -/
theorem teletex_spellings_encode :
    let s := Schema.string .teletex ⟨1, some 1⟩
    let omitted := Value.teletex [.controlSequence 107 [] [0x20] 0x4B]
    let written := Value.teletex [.controlSequence 107 [0x30] [0x20] 0x4B]
    SameValue s omitted written ∧
      Encodes s omitted [0x14, 3, 0x9B, 0x20, 0x4B] ∧
      Encodes s written [0x14, 4, 0x9B, 0x30, 0x20, 0x4B] := by
  have h := Charsets.Iso2022.teletex_shs_spellings
  refine ⟨SameValue.teletex h.2.2.1, ?_, ?_⟩
  · refine ⟨.prim (Tag.univ 20) [0x9B, 0x20, 0x4B], ?_, ?_, rfl⟩
    · simp only [Schema.closed]
      exact Enc.prim (k := .string .teletex) rfl (by simp [Schema.IsNamedBits])
        ⟨_, h.1, rfl⟩ (by simp [Schema.SizeOk, SizeRange.Contains]) (by simp [Schema.ValueOk])
    · exact LengthsOk.prim (by simp [LengthEncodable, base256])
  · refine ⟨.prim (Tag.univ 20) [0x9B, 0x30, 0x20, 0x4B], ?_, ?_, rfl⟩
    · simp only [Schema.closed]
      exact Enc.prim (k := .string .teletex) rfl (by simp [Schema.IsNamedBits])
        ⟨_, h.2.1, rfl⟩ (by simp [Schema.SizeOk, SizeRange.Contains]) (by simp [Schema.ValueOk])
    · exact LengthsOk.prim (by simp [LengthEncodable, base256])

/-- A reversed SIZE range has no legal subtype declaration. -/
example : ¬ SizeRange.Nonempty ⟨2, some 1⟩ := by
  simp [SizeRange.Nonempty, SizeRange.Contains]

/-! ## Standard examples

These are the published values, not round trips through an implementation.
The RFC 8410 examples exercise the DER layer used by the key and TLS specs.
-/

/-- X.690 8.19.5: the OID {2 999 3} has contents 88 37 03. -/
example : base128 1079 = [8, 55] ∧
    markContinuation [8, 55] = [0x88, 0x37] ∧
    Node.encode (.prim (Tag.univ 6) [0x88, 0x37, 0x03]) =
      [0x06, 0x03, 0x88, 0x37, 0x03] := by decide +kernel

/-- X.690 11.7: all three valid GeneralizedTime examples. -/
example :
    GenTimeContent "19920521000000Z".toUTF8.toList ⟨1992, 5, 21, 0, 0, 0, []⟩ ∧
    GenTimeContent "19920622123421Z".toUTF8.toList ⟨1992, 6, 22, 12, 34, 21, []⟩ ∧
    GenTimeContent "19920722132100.3Z".toUTF8.toList ⟨1992, 7, 22, 13, 21, 0, [3]⟩ := by
  simp only [GenTimeContent, ValidDate]
  decide +kernel

/-- X.690 11.7: incorrect midnight and both trailing-zero examples fail. -/
example :
    ¬ GenTimeContent "19920520240000Z".toUTF8.toList ⟨1992, 5, 20, 24, 0, 0, []⟩ ∧
    ¬ GenTimeContent "19920622123421.0Z".toUTF8.toList ⟨1992, 6, 22, 12, 34, 21, [0]⟩ ∧
    ¬ GenTimeContent "19920722132100.30Z".toUTF8.toList ⟨1992, 7, 22, 13, 21, 0, [3, 0]⟩ := by
  simp only [GenTimeContent, ValidDate]
  decide +kernel

/-- X.690 11.8.4 and 11.8.5: all five UTCTime examples. -/
example :
    UtcTimeContent "920521000000Z".toUTF8.toList ⟨92, 5, 21, 0, 0, 0⟩ ∧
    UtcTimeContent "920622123421Z".toUTF8.toList ⟨92, 6, 22, 12, 34, 21⟩ ∧
    UtcTimeContent "920722132100Z".toUTF8.toList ⟨92, 7, 22, 13, 21, 0⟩ ∧
    ¬ UtcTimeContent "920520240000Z".toUTF8.toList ⟨92, 5, 20, 24, 0, 0⟩ ∧
    ¬ UtcTimeContent "9207221321Z".toUTF8.toList ⟨92, 7, 22, 13, 21, 0⟩ := by
  simp only [UtcTimeContent, ValidDate]
  decide +kernel

set_option maxRecDepth 2048 in
/-- RFC 8410 section 10.3: the Ed25519 algorithm sequence has no parameters. -/
example :
    Node.encode (.cons (Tag.univ 16) [.prim (Tag.univ 6) [0x2B, 0x65, 0x70]]) =
      [0x30, 0x05, 0x06, 0x03, 0x2B, 0x65, 0x70] ∧
    readLength [0x80] = .error .indefiniteLength ∧
    readLength [0x81, 0x05] = .error .lengthNotMinimal := by
  constructor
  · decide +kernel
  · constructor <;> rfl

end Asn1Spec
