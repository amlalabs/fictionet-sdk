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
| X.690 8.23.7 to 8.23.10; X.680 41 | UCS strings use their fixed character encoding, valid scalar repertoire and permitted control forms. | `StringContent`, `UcsControlContent`, `C1Representation`, `NoEscapeSequence` |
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

/- States no RFC rule: octet strings. -/
/-- Octet strings. -/
abbrev Bytes := List UInt8

/-! ## Tags (X.690 8.1.2, X.680 8) -/

/- RFC text (verbatim):
X.680 8.1:
  8.1       A tag is specified (either within the text of this Recommendation | International Standard or by using a type
  prefix) by giving a class and a number within the class. The class is one of:
               –    universal;
               –    application;
               –    private;
               –    context-specific.

X.690 8.1.2.2:
  8.1.2.2 For tags with a number ranging from zero to 30 (inclusive), the identifier octets shall comprise a single octet encoded
  as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as specified in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall encode the number of the tag as a binary integer with bit 5 as the most significant bit.

                                                    Table 1 – Encoding of class of tag

                                                Class                      Bit 8            Bit 7

                                Universal                                   0                 0
                                Application                                 0                 1
                                Context-specific                            1                 0
                                Private                                     1                 1
-/
/-- The four tag classes (X.680 8.1, X.690 8.1.2.2 Table 1). -/
inductive TagClass where
  | universal
  | application
  | contextSpecific
  | «private»
  deriving DecidableEq, Repr

/- RFC text (verbatim):
X.690 8.1.2.2:
  8.1.2.2 For tags with a number ranging from zero to 30 (inclusive), the identifier octets shall comprise a single octet encoded
  as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as specified in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall encode the number of the tag as a binary integer with bit 5 as the most significant bit.

                                                    Table 1 – Encoding of class of tag

                                                Class                      Bit 8            Bit 7

                                Universal                                   0                 0
                                Application                                 0                 1
                                Context-specific                            1                 0
                                Private                                     1                 1

X.680 8.6:
  8.6          The canonical order for tags is based on the outermost tag of each type and is defined as follows:
               a)   those elements or alternatives with universal class tags shall appear first, followed by those with
                    application class tags, followed by those with context-specific tags, followed by those with private class
                    tags;
               b)   within each class of tags, the elements or alternatives shall appear in ascending order of their tag
                    numbers.

                                       Table 1 – Universal class tag assignments
       UNIVERSAL 0                        Reserved for use by the encoding rules
       UNIVERSAL 1                        Boolean type
       UNIVERSAL 2                        Integer type
       UNIVERSAL 3                        Bitstring type
       UNIVERSAL 4                        Octetstring type
       UNIVERSAL 5                        Null type
       UNIVERSAL 6                        Object identifier type
       UNIVERSAL 7                        Object descriptor type
       UNIVERSAL 8                        External type and Instance-of type
       UNIVERSAL 9                        Real type
       UNIVERSAL 10                       Enumerated type
       UNIVERSAL 11                       Embedded-pdv type
       UNIVERSAL 12                       UTF8String type
       UNIVERSAL 13                       Relative object identifier type
       UNIVERSAL 14                       The time type
       UNIVERSAL 15                       Reserved for future editions of this Recommendation | International Standard
       UNIVERSAL 16                       Sequence and Sequence-of types
       UNIVERSAL 17                       Set and Set-of types
       UNIVERSAL 18-22, 25-30             Character string types
       UNIVERSAL 23-24                    UTCTime and GeneralizedTime
       UNIVERSAL 31-34                    DATE, TIME-OF-DAY, DATE-TIME and DURATION respectively
       UNIVERSAL 35                       OID internationalized resource identifier type
       UNIVERSAL 36                       Relative OID internationalized resource identifier type
       UNIVERSAL 37-...                   Reserved for addenda to this Recommendation | International Standard
-/
/-- Bits 8 and 7 of the leading identifier octet, as a number 0 to 3
(X.690 8.1.2.2 a) and Table 1). Also the class order of X.680 8.6 a). -/
def TagClass.bits : TagClass → Nat
  | .universal => 0
  | .application => 1
  | .contextSpecific => 2
  | .private => 3

/- RFC text (verbatim):
X.690 8.1.2.2:
  8.1.2.2 For tags with a number ranging from zero to 30 (inclusive), the identifier octets shall comprise a single octet encoded
  as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as specified in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall encode the number of the tag as a binary integer with bit 5 as the most significant bit.

                                                    Table 1 – Encoding of class of tag

                                                Class                      Bit 8            Bit 7

                                Universal                                   0                 0
                                Application                                 0                 1
                                Context-specific                            1                 0
                                Private                                     1                 1
-/
/-- The class named by bits 8 and 7 (X.690 Table 1). -/
def TagClass.ofBits (n : Nat) : TagClass :=
  match n % 4 with
  | 0 => .universal
  | 1 => .application
  | 2 => .contextSpecific
  | _ => .private

/- RFC text (verbatim):
X.680 8.1:
  8.1       A tag is specified (either within the text of this Recommendation | International Standard or by using a type
  prefix) by giving a class and a number within the class. The class is one of:
               –    universal;
               –    application;
               –    private;
               –    context-specific.

X.690 8.1.2.4:
  8.1.2.4 For tags with a number greater than or equal to 31, the identifier shall comprise a leading octet followed by one or
  more subsequent octets.
-/
/-- A tag: class and number (X.680 8.1). The number is any natural number
(X.690 8.1.2.4 places no upper limit). -/
structure Tag where
  cls : TagClass
  number : Nat
  deriving DecidableEq, Repr

/- RFC text (verbatim):
X.680 8.4:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/
/-- The universal class tag with number `n` (X.680 8.4 Table 1). -/
def Tag.univ (n : Nat) : Tag := ⟨.universal, n⟩

/- RFC text (verbatim):
X.680 8.1:
  8.1       A tag is specified (either within the text of this Recommendation | International Standard or by using a type
  prefix) by giving a class and a number within the class. The class is one of:
               –    universal;
               –    application;
               –    private;
               –    context-specific.
-/
/-- The context-specific class tag with number `n` (X.680 8.1). -/
def Tag.ctx (n : Nat) : Tag := ⟨.contextSpecific, n⟩

/- RFC text (verbatim):
X.680 8.6:
  8.6          The canonical order for tags is based on the outermost tag of each type and is defined as follows:
               a)   those elements or alternatives with universal class tags shall appear first, followed by those with
                    application class tags, followed by those with context-specific tags, followed by those with private class
                    tags;
               b)   within each class of tags, the elements or alternatives shall appear in ascending order of their tag
                    numbers.

                                       Table 1 – Universal class tag assignments
       UNIVERSAL 0                        Reserved for use by the encoding rules
       UNIVERSAL 1                        Boolean type
       UNIVERSAL 2                        Integer type
       UNIVERSAL 3                        Bitstring type
       UNIVERSAL 4                        Octetstring type
       UNIVERSAL 5                        Null type
       UNIVERSAL 6                        Object identifier type
       UNIVERSAL 7                        Object descriptor type
       UNIVERSAL 8                        External type and Instance-of type
       UNIVERSAL 9                        Real type
       UNIVERSAL 10                       Enumerated type
       UNIVERSAL 11                       Embedded-pdv type
       UNIVERSAL 12                       UTF8String type
       UNIVERSAL 13                       Relative object identifier type
       UNIVERSAL 14                       The time type
       UNIVERSAL 15                       Reserved for future editions of this Recommendation | International Standard
       UNIVERSAL 16                       Sequence and Sequence-of types
       UNIVERSAL 17                       Set and Set-of types
       UNIVERSAL 18-22, 25-30             Character string types
       UNIVERSAL 23-24                    UTCTime and GeneralizedTime
       UNIVERSAL 31-34                    DATE, TIME-OF-DAY, DATE-TIME and DURATION respectively
       UNIVERSAL 35                       OID internationalized resource identifier type
       UNIVERSAL 36                       Relative OID internationalized resource identifier type
       UNIVERSAL 37-...                   Reserved for addenda to this Recommendation | International Standard
-/
/-- The canonical tag order of X.680 8.6: universal, then application, then
context-specific, then private; within a class, ascending number. -/
def Tag.lt (a b : Tag) : Prop :=
  a.cls.bits < b.cls.bits ∨ (a.cls = b.cls ∧ a.number < b.number)

/-! ## Numbers in base 128 and base 256 -/

/- States no RFC rule: base-128 digits of a number; X.690 8.1.2.4.2 and 8.19.2 are quoted where they are used. -/
/-- The base-128 digits of `n`, most significant first, with no leading zero
digit (a single zero digit for `n = 0`). -/
def base128 (n : Nat) : List Nat :=
  if n < 128 then [n] else base128 (n / 128) ++ [n % 128]
decreasing_by omega

/- States no RFC rule: base-256 digits of a number; X.690 8.1.3.5 and 10.1 are quoted where they are used. -/
/-- The base-256 digits of `n`, most significant first, with no leading zero
digit (a single zero digit for `n = 0`). -/
def base256 (n : Nat) : List Nat :=
  if n < 256 then [n] else base256 (n / 256) ++ [n % 256]
decreasing_by omega

/- RFC text (verbatim):
X.690 8.1.2.4.2:
  8.1.2.4.2 The subsequent octets shall encode the number of the tag as follows:
            a)   bit 8 of each octet shall be set to one unless it is the last octet of the identifier octets;
            b)   bits 7 to 1 of the first subsequent octet, followed by bits 7 to 1 of the second subsequent octet, followed in turn
                 by bits 7 to 1 of each further octet, up to and including the last subsequent octet in the identifier octets shall be
                 the encoding of an unsigned binary integer equal to the tag number, with bit 7 of the first subsequent octet as
                 the most significant bit;
            c)   bits 7 to 1 of the first subsequent octet shall not all be zero.
-/
/-- Base-128 digits as octets with bit 8 set on every octet but the last
(X.690 8.1.2.4.2 a), 8.19.2). -/
def markContinuation : List Nat → Bytes
  | [] => []
  | [d] => [UInt8.ofNat d]
  | d :: ds => UInt8.ofNat (d + 128) :: markContinuation ds

/- States no RFC rule: the unsigned big-endian value of octets. -/
/-- The unsigned big-endian value of a list of octets. -/
def bigEndian (c : Bytes) : Nat :=
  c.foldl (fun acc b => acc * 256 + b.toNat) 0

/- RFC text (verbatim):
X.690 8.1.2.4.2:
  8.1.2.4.2 The subsequent octets shall encode the number of the tag as follows:
            a)   bit 8 of each octet shall be set to one unless it is the last octet of the identifier octets;
            b)   bits 7 to 1 of the first subsequent octet, followed by bits 7 to 1 of the second subsequent octet, followed in turn
                 by bits 7 to 1 of each further octet, up to and including the last subsequent octet in the identifier octets shall be
                 the encoding of an unsigned binary integer equal to the tag number, with bit 7 of the first subsequent octet as
                 the most significant bit;
            c)   bits 7 to 1 of the first subsequent octet shall not all be zero.
-/
/-- The value of bits 7 to 1 of a series of octets, bit 7 of the first octet
most significant (X.690 8.1.2.4.2 b), 8.19.2). -/
def base128Value (g : Bytes) : Nat :=
  g.foldl (fun acc b => acc * 128 + b.toNat % 128) 0

/-! ## Identifier and length octets: what an encoder writes -/

/- RFC text (verbatim):
X.690 8.1.2.2:
  8.1.2.2 For tags with a number ranging from zero to 30 (inclusive), the identifier octets shall comprise a single octet encoded
  as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as specified in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall encode the number of the tag as a binary integer with bit 5 as the most significant bit.

                                                    Table 1 – Encoding of class of tag

                                                Class                      Bit 8            Bit 7

                                Universal                                   0                 0
                                Application                                 0                 1
                                Context-specific                            1                 0
                                Private                                     1                 1
-/
/-- The DER identifier octets for a tag and form.
X.690 8.1.2.2 (numbers 0 to 30: one octet), 8.1.2.4 (numbers 31 and up:
leading octet with bits 5 to 1 all one, then the number in base 128 with no
leading zero digit, 8.1.2.4.2 c)), 8.1.2.5 (bit 6 is one exactly for a
constructed encoding). -/
def identifierOctets (t : Tag) (constructed : Bool) : Bytes :=
  let lead := t.cls.bits * 64 + (if constructed then 32 else 0)
  if t.number ≤ 30 then [UInt8.ofNat (lead + t.number)]
  else UInt8.ofNat (lead + 31) :: markContinuation (base128 t.number)

/- RFC text (verbatim):
X.690 8.1.3.5:
  8.1.3.5 In the long form, the length octets shall consist of an initial octet and one or more subsequent octets. The initial
  octet shall be encoded as follows:
             a)   bit 8 shall be one;
             b)   bits 7 to 1 shall encode the number of subsequent octets in the length octets, as an unsigned binary integer with
                  bit 7 as the most significant bit;
             c)   the value 111111112 shall not be used.
                      NOTE 1 – This restriction is introduced for possible future extension.

  Bits 8 to 1 of the first subsequent octet, followed by bits 8 to 1 of the second subsequent octet, followed in turn by bits 8 to 1
  of each further octet up to and including the last subsequent octet, shall be the encoding of an unsigned binary integer equal
  to the number of octets in the contents octets, with bit 8 of the first subsequent octet as the most significant bit.

  EXAMPLE
             L = 201 can be encoded as:
                                                         100000012
                                                         110010012
      NOTE 2 – In the long form, it is a sender's option whether to use more length octets than the minimum necessary.
-/
/-- A content length DER can express. X.690 8.1.3.5: the initial octet of the
long form counts the subsequent octets in bits 7 to 1, and the value 11111111
is not used, so at most 126 subsequent octets exist. -/
def LengthEncodable (n : Nat) : Prop := (base256 n).length ≤ 126

/- RFC text (verbatim):
X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]
-/
/-- The DER length octets for a content length (X.690 10.1: the definite form
in the fewest octets; 8.1.3.4 short form for 0 to 127; 8.1.3.5 long form
otherwise). Only meaningful when `LengthEncodable n`. -/
def lengthOctets (n : Nat) : Bytes :=
  if n ≤ 127 then [UInt8.ofNat n]
  else UInt8.ofNat (128 + (base256 n).length) :: (base256 n).map UInt8.ofNat

/-! ## Errors

X.690 defines no error codes. Each error below names the rule an input breaks. -/

/- States no RFC rule: X.690 defines no error codes; each constructor names the clause an input breaks. -/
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

/- RFC text (verbatim):
X.690 8.1.2.4.2:
  8.1.2.4.2 The subsequent octets shall encode the number of the tag as follows:
            a)   bit 8 of each octet shall be set to one unless it is the last octet of the identifier octets;
            b)   bits 7 to 1 of the first subsequent octet, followed by bits 7 to 1 of the second subsequent octet, followed in turn
                 by bits 7 to 1 of each further octet, up to and including the last subsequent octet in the identifier octets shall be
                 the encoding of an unsigned binary integer equal to the tag number, with bit 7 of the first subsequent octet as
                 the most significant bit;
            c)   bits 7 to 1 of the first subsequent octet shall not all be zero.
-/
/-- Read the subsequent identifier octets of a high tag number: octets with
bit 8 set continue, the first octet with bit 8 clear is the last
(X.690 8.1.2.4.2 a), b)). -/
def readTagNumber : Bytes → Nat → Except Error (Nat × Bytes)
  | [], _ => .error .truncated
  | b :: rest, acc =>
    let acc' := acc * 128 + b.toNat % 128
    if b.toNat ≥ 128 then readTagNumber rest acc' else .ok (acc', rest)

/- RFC text (verbatim):
X.690 8.1.2.1:
  8.1.2.1   The identifier octets shall encode the ASN.1 tag (class and number) of the type of the data value.

X.690 8.1.2.2:
  8.1.2.2 For tags with a number ranging from zero to 30 (inclusive), the identifier octets shall comprise a single octet encoded
  as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as specified in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall encode the number of the tag as a binary integer with bit 5 as the most significant bit.

                                                    Table 1 – Encoding of class of tag

                                                Class                      Bit 8            Bit 7

                                Universal                                   0                 0
                                Application                                 0                 1
                                Context-specific                            1                 0
                                Private                                     1                 1

X.690 8.1.2.4:
  8.1.2.4 For tags with a number greater than or equal to 31, the identifier shall comprise a leading octet followed by one or
  more subsequent octets.

X.690 8.1.2.4.1:
  8.1.2.4.1 The leading octet shall be encoded as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as listed in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall be encoded as 111112.

X.690 8.1.2.4.2:
  8.1.2.4.2 The subsequent octets shall encode the number of the tag as follows:
            a)   bit 8 of each octet shall be set to one unless it is the last octet of the identifier octets;
            b)   bits 7 to 1 of the first subsequent octet, followed by bits 7 to 1 of the second subsequent octet, followed in turn
                 by bits 7 to 1 of each further octet, up to and including the last subsequent octet in the identifier octets shall be
                 the encoding of an unsigned binary integer equal to the tag number, with bit 7 of the first subsequent octet as
                 the most significant bit;
            c)   bits 7 to 1 of the first subsequent octet shall not all be zero.

X.690 8.1.2.5:
  8.1.2.5   Bit 6 shall be set to zero if the encoding is primitive, and shall be set to one if the encoding is constructed.
     NOTE – Subsequent subclauses specify whether the encoding is primitive or constructed for each type.
-/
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

/- RFC text (verbatim):
X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]
-/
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

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).
-/
/-- A decoded header. -/
structure Header where
  tag : Tag
  constructed : Bool
  length : Nat

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).

X.690 8.1.3.3:
  8.1.3.3 For the definite form, the length octets shall consist of one or more octets, and shall represent the number of octets
  in the contents octets using either the short form (see 8.1.3.4) or the long form (see 8.1.3.5) as a sender's option.
      NOTE – The short form can only be used if the number of octets in the contents octets is less than or equal to 127.

X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]
-/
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

/- States no RFC rule: the tag of the first TLV of some octets. -/
/-- The tag of the TLV at the start of `b`, when its header reads. -/
def tlvTag? (b : Bytes) : Option Tag :=
  match readTlv b with
  | .ok (h, _, _) => some h.tag
  | .error _ => none

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.
-/
/-- `b` splits into consecutive complete TLVs `ts` (X.690 8.9.2, 8.10.2:
the contents of a constructed encoding are complete encodings one after
another). -/
inductive SplitTlvs : Bytes → List Bytes → Prop where
  | nil : SplitTlvs [] []
  | cons {b t r : Bytes} {h : Header} {c : Bytes} {ts : List Bytes} :
      readTlv b = .ok (h, c, r) → b = t ++ r → SplitTlvs r ts → SplitTlvs b (t :: ts)

/-! ## TLV trees -/

/- RFC text (verbatim):
X.690 8.1.1:
  8.1.1        Structure of an encoding
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).
  8.1.1.2      The end-of-contents octets shall not be present unless the value of the length octets requires them to be present (see
  8.1.3).

  8.1.1.3 Figure 1 illustrates the structure of an encoding (primitive or constructed). Figure 2 illustrates an alternative
  constructed encoding.

                                                   Figure 1 – Structure of an encoding

                                            Figure 2 – An alternative constructed encoding

  8.1.1.4 Encodings specified in this Recommendation | International Standard are not affected by either the ASN.1 subtype
  notation or the ASN.1 type extensibility notation.
      NOTE – This means that all constraint notation is ignored when determining encodings, and all extensibility markers in CHOICE,
      SEQUENCE and SET are ignored, with the extensions treated as if they were in the extension root of the type.

  8.1.1.5 There are no encoding instructions (see Rec. ITU-T X.680 | ISO/IEC 8824-1, 3.8.27) defined for the encoding rules
  specified in this Recommendation | International Standard.
-/
/-- A DER encoding as a tree: a primitive encoding with its contents octets,
or a constructed encoding with the encodings inside it (X.690 8.1.1). -/
inductive Node where
  | prim (tag : Tag) (contents : Bytes)
  | cons (tag : Tag) (children : List Node)
  deriving Repr

/- States no RFC rule: the tag of an encoding tree node. -/
def Node.tag : Node → Tag
  | .prim t _ => t
  | .cons t _ => t

mutual
/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).
-/
/-- The octets of a node: identifier, length, contents (X.690 8.1.1.1), with
no end-of-contents octets since the length is definite (8.1.1.2, 8.1.5). -/
def Node.encode : Node → Bytes
  | .prim t c => identifierOctets t false ++ lengthOctets c.length ++ c
  | .cons t cs =>
    let contents := Node.encodeAll cs
    identifierOctets t true ++ lengthOctets contents.length ++ contents
/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.
-/
/-- The concatenated encodings of a list of nodes. -/
def Node.encodeAll : List Node → Bytes
  | [] => []
  | n :: ns => Node.encode n ++ Node.encodeAll ns
end

/- RFC text (verbatim):
X.690 8.1.3.5:
  8.1.3.5 In the long form, the length octets shall consist of an initial octet and one or more subsequent octets. The initial
  octet shall be encoded as follows:
             a)   bit 8 shall be one;
             b)   bits 7 to 1 shall encode the number of subsequent octets in the length octets, as an unsigned binary integer with
                  bit 7 as the most significant bit;
             c)   the value 111111112 shall not be used.
                      NOTE 1 – This restriction is introduced for possible future extension.

  Bits 8 to 1 of the first subsequent octet, followed by bits 8 to 1 of the second subsequent octet, followed in turn by bits 8 to 1
  of each further octet up to and including the last subsequent octet, shall be the encoding of an unsigned binary integer equal
  to the number of octets in the contents octets, with bit 8 of the first subsequent octet as the most significant bit.

  EXAMPLE
             L = 201 can be encoded as:
                                                         100000012
                                                         110010012
      NOTE 2 – In the long form, it is a sender's option whether to use more length octets than the minimum necessary.
-/
/-- Every length in the tree fits the length octets (X.690 8.1.3.5). -/
inductive LengthsOk : Node → Prop where
  | prim {t : Tag} {c : Bytes} : LengthEncodable c.length → LengthsOk (.prim t c)
  | cons {t : Tag} {cs : List Node} :
      LengthEncodable (Node.encodeAll cs).length → (∀ x, x ∈ cs → LengthsOk x) →
      LengthsOk (.cons t cs)

/- RFC text (verbatim):
X.690 8.14.4:
  8.14.4    If implicit tagging was used in the definition of the type, then:
            a)     the encoding shall be constructed if the base encoding is constructed, and shall be primitive otherwise; and
            b)     the contents octets shall be the same as the contents octets of the base encoding.
  EXAMPLE
  With ASN.1 type definitions (in an explicit tagging environment) of:
  Type1 ::= VisibleString
  Type2 ::= [APPLICATION 3] IMPLICIT Type1
  Type3 ::= [2] Type2
  Type4 ::= [APPLICATION 7] IMPLICIT Type3
  Type5 ::= [2] IMPLICIT Type2

  a value of:
  "Jones"

  is encoded as follows:
            For Type1:
            VisibleString       Length         Contents
            1A16                0516           4A6F6E657316
            For Type2:
            [Application 3]     Length         Contents
            4316                0516           4A6F6E657316
            For Type3:
            [2]                 Length         Contents
            A216                0716
                                               [APPLICATION 3] Length              Contents
                                               4316            0516                4A6F6E657316
            For Type4:
            [Application 7]     Length         Contents
            6716                0716
                                               [APPLICATION 3] Length              Contents
                                               4316            0516                4A6F6E657316
            For Type5:
            [2]                 Length         Contents
            8216                0516           4A6F6E657316
-/
/-- Implicit tagging: the base encoding with its tag replaced, its form and
contents kept (X.690 8.14.4 a), b)). -/
def Node.retag (t : Tag) : Node → Node
  | .prim _ c => .prim t c
  | .cons _ cs => .cons t cs

/- RFC text (verbatim):
X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/
/-- X.690 11.6: compare encodings as octet strings, the shorter padded at its
trailing end with zero octets. -/
def padTo (n : Nat) (l : Bytes) : List Nat :=
  l.map UInt8.toNat ++ List.replicate (n - l.length) 0

/- RFC text (verbatim):
X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/
/-- Lexicographic "less than or equal" on lists of equal length. -/
def lexLe : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexLe as bs)

/- RFC text (verbatim):
X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/
/-- `x` is not after `y` in the order of X.690 11.6. -/
def PaddedLe (x y : Bytes) : Prop :=
  lexLe (padTo (max x.length y.length) x) (padTo (max x.length y.length) y)

/-! ## Values -/

/- RFC text (verbatim):
X.680 8.4:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/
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

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/
def StringKind.tagNumber : StringKind → Nat
  | .utf8 => 12
  | .numeric => 18
  | .printable => 19
  | .teletex => 20
  | .ia5 => 22
  | .visible => 26
  | .universal => 28
  | .bmp => 30

/- RFC text (verbatim):
X.690 11.8:
  11.8      UTCTime
  11.8.1    The encoding shall terminate with "Z", as described in the ITU-T X.680 | ISO/IEC 8824-1 clause on UTCTime.

  11.8.2     The seconds element shall always be present.
  11.8.3     Midnight (GMT) shall be represented in the form:
             "YYMMDD000000Z"
  where "YYMMDD" represents the day following the midnight in question.

  11.8.4     Examples of valid representations
  "920521000000Z"
  "920622123421Z"
  "920722132100Z"

  11.8.5     Examples of invalid representations
             "920520240000Z"                     (midnight represented incorrectly)
             "9207221321Z"                         (seconds of "00" omitted)
-/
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

/- RFC text (verbatim):
RFC 5280 4.1.2.5.1:
  4.1.2.5.1.  UTCTime

     The universal time type, UTCTime, is a standard ASN.1 type intended
     for representation of dates and time.  UTCTime specifies the year
     through the two low-order digits and time is specified to the
     precision of one minute or one second.  UTCTime includes either Z
     (for Zulu, or Greenwich Mean Time) or a time differential.

     For the purposes of this profile, UTCTime values MUST be expressed in
     Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
     YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
     systems MUST interpret the year field (YY) as follows:

        Where YY is greater than or equal to 50, the year SHALL be
        interpreted as 19YY; and

        Where YY is less than 50, the year SHALL be interpreted as 20YY.

X.680 47.3:
  47.3       The type is defined, using ASN.1, as follows:
             UTCTime ::= [UNIVERSAL 23] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are the juxtaposition of:
             a)   the six digits YYMMDD where YY is the two low-order digits of the Christian year, MM is the month
                  (counting January as 01), and DD is the day of the month (01 to 31); and
             b)   either:
                  1)   the four digits hhmm where hh is hour (00 to 23) and mm is minutes (00 to 59); or
                  2)   the six digits hhmmss where hh and mm are as in 1) above, and ss is seconds (00 to 59); and
             c)   either:
                  1)   the character Z; or
                  2)   one of the characters + or -, followed by hhmm, where hh is hour and mm is minutes.
  The alternatives in b) above allow varying precisions in the specification of the time.
  In alternative c) 1), the time is coordinated universal time. In alternative c) 2), the time (t1) specified by a) and b) above
  is the local time of day; the time differential (t2) specified by c) 2) above enables the coordinated universal time to be
  determined as follows:
             Coordinated universal time is t1 − t2
  EXAMPLE 1 – If local time of day is 7am on 2 January 1982 and coordinated universal time is 12 noon on 2 January
  1982, the value of UTCTime is either of:
             –    "8201021200Z"; or
             –    "8201020700-0500".

  EXAMPLE 2 – If local time of day is 7am on 2 January 2001 and coordinated universal time is 12 noon on 2 January
  2001, the value of UTCTime is either of:
             –    "0101021200Z"; or
             –    "0101020700-0500".
-/
/-- The four-digit year a UTCTime denotes in X.509: 50 to 99 mean 1950 to
1999, 00 to 49 mean 2000 to 2049 (RFC 5280 4.1.2.5.1). X.680 47.3 gives only
the two low-order digits; this rule is what X.509 adds. -/
def UtcTime.fullYear (t : UtcTime) : Nat :=
  if t.year2 ≥ 50 then 1900 + t.year2 else 2000 + t.year2

/- RFC text (verbatim):
X.690 11.7:
  11.7      GeneralizedTime
  11.7.1    The encoding shall terminate with a "Z", as described in the Rec. ITU-T X.680 | ISO/IEC 8824-1 clause on
  GeneralizedTime.

  11.7.2    The seconds element shall always be present.
  11.7.3 The fractional-seconds elements, if present, shall omit all trailing zeros; if the elements correspond to 0, they shall
  be wholly omitted, and the decimal point element also shall be omitted.
  Example
  A seconds element of "26.000" shall be represented as "26"; a seconds element of "26.5200" shall be represented as "26.52".
  11.7.4    The decimal point element, if present, shall be the point option ".".
  11.7.5    Midnight (GMT) shall be represented in the form:
            "YYYYMMDD000000Z"
  where "YYYYMMDD" represents the day following the midnight in question.
  Example
  Examples of valid representations:
  "19920521000000Z"
  "19920622123421Z"
  "19920722132100.3Z"

  Examples of invalid representations:
            "19920520240000Z"                    (midnight represented incorrectly)
            "19920622123421.0Z"                  (spurious trailing zeros)
            "19920722132100.30Z"                 (spurious trailing zeros)
-/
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

/- States no RFC rule: the decoded values of the types in scope; what each value is follows from the type, stated by PrimDecodes and Enc. -/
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

/- RFC text (verbatim):
X.680 51.5:
  51.5      Size constraint
  51.5.1    The "SizeConstraint" notation shall be:
                 SizeConstraint ::= SIZE Constraint
  51.5.2 A "SizeConstraint" can only be applied to bit string types, octet string types, character string types, set-of
  types or sequence-of types.

  51.5.3 The "Constraint" specifies the permitted integer values for the length of the specified values, and takes the
  form of any constraint which can be applied to the following parent type:
              INTEGER (0 .. MAX)

  The "Constraint" shall use the "SubtypeConstraint" alternative of "ConstraintSpec".
  51.5.4      The unit of measure depends on the parent type, as follows:
              Type                             Unit of measure
              bit string                       bit
              octet string                     octet
              character string                 character
              set-of                           component value
              sequence-of                      component value
       NOTE – The count of the number of characters specified in this subclause for determining the size of a character string value
       shall be clearly distinguished from a count of octets. The count of characters shall be interpreted according to the definition of the
       collection of characters used in the type, in particular, in relation to references to the standards, tables or registration numbers in a
       register which can appear in such a definition.
-/
/-- A SIZE constraint: a minimum and an optional maximum (X.680 51.5). -/
structure SizeRange where
  min : Nat
  max : Option Nat

/- RFC text (verbatim):
X.680 51.5:
  51.5      Size constraint
  51.5.1    The "SizeConstraint" notation shall be:
                 SizeConstraint ::= SIZE Constraint
  51.5.2 A "SizeConstraint" can only be applied to bit string types, octet string types, character string types, set-of
  types or sequence-of types.

  51.5.3 The "Constraint" specifies the permitted integer values for the length of the specified values, and takes the
  form of any constraint which can be applied to the following parent type:
              INTEGER (0 .. MAX)

  The "Constraint" shall use the "SubtypeConstraint" alternative of "ConstraintSpec".
  51.5.4      The unit of measure depends on the parent type, as follows:
              Type                             Unit of measure
              bit string                       bit
              octet string                     octet
              character string                 character
              set-of                           component value
              sequence-of                      component value
       NOTE – The count of the number of characters specified in this subclause for determining the size of a character string value
       shall be clearly distinguished from a count of octets. The count of characters shall be interpreted according to the definition of the
       collection of characters used in the type, in particular, in relation to references to the standards, tables or registration numbers in a
       register which can appear in such a definition.
-/
/-- No SIZE constraint. -/
def SizeRange.any : SizeRange := ⟨0, none⟩

/- RFC text (verbatim):
X.680 51.5:
  51.5      Size constraint
  51.5.1    The "SizeConstraint" notation shall be:
                 SizeConstraint ::= SIZE Constraint
  51.5.2 A "SizeConstraint" can only be applied to bit string types, octet string types, character string types, set-of
  types or sequence-of types.

  51.5.3 The "Constraint" specifies the permitted integer values for the length of the specified values, and takes the
  form of any constraint which can be applied to the following parent type:
              INTEGER (0 .. MAX)

  The "Constraint" shall use the "SubtypeConstraint" alternative of "ConstraintSpec".
  51.5.4      The unit of measure depends on the parent type, as follows:
              Type                             Unit of measure
              bit string                       bit
              octet string                     octet
              character string                 character
              set-of                           component value
              sequence-of                      component value
       NOTE – The count of the number of characters specified in this subclause for determining the size of a character string value
       shall be clearly distinguished from a count of octets. The count of characters shall be interpreted according to the definition of the
       collection of characters used in the type, in particular, in relation to references to the standards, tables or registration numbers in a
       register which can appear in such a definition.
-/
def SizeRange.Contains (r : SizeRange) (n : Nat) : Prop :=
  r.min ≤ n ∧ ∀ m, r.max = some m → n ≤ m

/- RFC text (verbatim):
X.690 8.14.2:
  8.14.2 The encoding of a tagged value shall be derived from the complete encoding of the corresponding data value of the
  type appearing in the "TaggedType" notation (called the base encoding) as specified in 8.14.3 and 8.14.4.

X.690 8.14.3:
  8.14.3 If implicit tagging (see Rec. ITU-T X.680 | ISO/IEC 8824-1, 31.2.7) was not used in the definition of the type, the
  encoding shall be constructed and the contents octets shall be the complete base encoding.

X.690 8.14.4:
  8.14.4    If implicit tagging was used in the definition of the type, then:
            a)     the encoding shall be constructed if the base encoding is constructed, and shall be primitive otherwise; and
            b)     the contents octets shall be the same as the contents octets of the base encoding.
  EXAMPLE
  With ASN.1 type definitions (in an explicit tagging environment) of:
  Type1 ::= VisibleString
  Type2 ::= [APPLICATION 3] IMPLICIT Type1
  Type3 ::= [2] Type2
  Type4 ::= [APPLICATION 7] IMPLICIT Type3
  Type5 ::= [2] IMPLICIT Type2

  a value of:
  "Jones"

  is encoded as follows:
            For Type1:
            VisibleString       Length         Contents
            1A16                0516           4A6F6E657316
            For Type2:
            [Application 3]     Length         Contents
            4316                0516           4A6F6E657316
            For Type3:
            [2]                 Length         Contents
            A216                0716
                                               [APPLICATION 3] Length              Contents
                                               4316            0516                4A6F6E657316
            For Type4:
            [Application 7]     Length         Contents
            6716                0716
                                               [APPLICATION 3] Length              Contents
                                               4316            0516                4A6F6E657316
            For Type5:
            [2]                 Length         Contents
            8216                0516           4A6F6E657316
-/
inductive TagMode where
  | explicit
  | implicit
  deriving DecidableEq, Repr

/- RFC text (verbatim):
X.680 25.1:
  25.1     The notation for defining a sequence type (see 3.8.67) shall be the "SequenceType":
                SequenceType ::=
                    SEQUENCE "{" "}"
                |   SEQUENCE "{" ExtensionAndException OptionalExtensionMarker "}"
                |   SEQUENCE "{" ComponentTypeLists "}"

                ExtensionAndException ::= "..." | "..." ExceptionSpec
                OptionalExtensionMarker ::= "," "..." | empty
                ComponentTypeLists ::=
                   RootComponentTypeList
                   |   RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       OptionalExtensionMarker
                |  RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       ExtensionEndMarker "," RootComponentTypeList
                   |   ExtensionAndException ExtensionAdditions ExtensionEndMarker ","
                       RootComponentTypeList
                |  ExtensionAndException ExtensionAdditions OptionalExtensionMarker
                RootComponentTypeList ::= ComponentTypeList
                ExtensionEndMarker ::= "," "..."
                ExtensionAdditions ::=
                    "," ExtensionAdditionList
                |   empty
                ExtensionAdditionList ::=
                    ExtensionAddition
                |   ExtensionAdditionList "," ExtensionAddition
                ExtensionAddition ::=
                    ComponentType
                |   ExtensionAdditionGroup
                ExtensionAdditionGroup ::= "[[" VersionNumber ComponentTypeList "]]"
                VersionNumber ::= empty | number ":"
                ComponentTypeList ::=
                   ComponentType
                |  ComponentTypeList "," ComponentType
                ComponentType ::=
                   NamedType
                |  NamedType OPTIONAL
                |  NamedType DEFAULT Value
                |  COMPONENTS OF Type
-/
/-- How a SEQUENCE or SET component may be absent (X.680 25.1). -/
inductive Presence where
  | required
  | optional
  | default (v : Value)

/- States no RFC rule: the ASN.1 types in scope, as written in a module; their encodings are stated by Enc. -/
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

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.9.3:
  8.9.3        The encoding of a data value may, but need not, be present for a type which was referenced with the keyword
  OPTIONAL or the keyword DEFAULT. If present, it shall appear in the encoding at the point corresponding to the appearance
  of the type in the ASN.1 definition.
  EXAMPLE
  If of type:
  SEQUENCE {name           IA5String,        ok   BOOLEAN}

  the value:
  {name     "Smith",        ok    TRUE}

  can be encoded as:
               Sequence       Length         Contents
               3016           0A16
                                             IA5String       Length        Contents
                                             1616            0516          "Smith"
                                             Boolean         Length        Contents
                                             0116            0116          FF16

X.680 25:
  25       Notation for sequence types
  25.1     The notation for defining a sequence type (see 3.8.67) shall be the "SequenceType":
                SequenceType ::=
                    SEQUENCE "{" "}"
                |   SEQUENCE "{" ExtensionAndException OptionalExtensionMarker "}"
                |   SEQUENCE "{" ComponentTypeLists "}"

                ExtensionAndException ::= "..." | "..." ExceptionSpec
                OptionalExtensionMarker ::= "," "..." | empty
                ComponentTypeLists ::=
                   RootComponentTypeList
                   |   RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       OptionalExtensionMarker
                |  RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       ExtensionEndMarker "," RootComponentTypeList
                   |   ExtensionAndException ExtensionAdditions ExtensionEndMarker ","
                       RootComponentTypeList
                |  ExtensionAndException ExtensionAdditions OptionalExtensionMarker
                RootComponentTypeList ::= ComponentTypeList
                ExtensionEndMarker ::= "," "..."
                ExtensionAdditions ::=
                    "," ExtensionAdditionList
                |   empty
                ExtensionAdditionList ::=
                    ExtensionAddition
                |   ExtensionAdditionList "," ExtensionAddition
                ExtensionAddition ::=
                    ComponentType
                |   ExtensionAdditionGroup
                ExtensionAdditionGroup ::= "[[" VersionNumber ComponentTypeList "]]"
                VersionNumber ::= empty | number ":"
                ComponentTypeList ::=
                   ComponentType
                |  ComponentTypeList "," ComponentType
                ComponentType ::=
                   NamedType
                |  NamedType OPTIONAL
                |  NamedType DEFAULT Value
                |  COMPONENTS OF Type

  25.2     For the purposes of the following clauses, a "PrefixedType" is defined to be a textually tagged type if either:
           a)   the "PrefixedType" is a "TaggedType"; or
           b)   the "Type" in the "PrefixedType" is a textually tagged type.

  25.3      When the "ComponentTypeLists" production occurs within the definition of a module for which automatic
  tagging is selected (see 13.3), and none of the occurrences of "NamedType" in any of the first three alternatives for
  "ComponentType" is a textually tagged type (see 25.2), then the automatic tagging transformation is selected for the
  entire "ComponentTypeLists", otherwise it is not.
       NOTE 1 – The use of the "TaggedType" notation within the definition of the list of components for a sequence type gives control
       of tags to the specifier, as opposed to automatic assignment by the automatic tagging mechanism. Therefore, in the following
       case:
              T ::= SEQUENCE { a INTEGER, b [1] BOOLEAN, c OCTET STRING }
       no automatic tagging is applied to the list of components a, b, c, even if this definition of sequence type T occurs within a module
       for which automatic tagging is selected.
       NOTE 2 – Only those occurrences of the "ComponentTypeLists" production appearing within a module where automatic tagging
       is selected are candidates for transformation by automatic tagging.

  25.4       The decision to apply the automatic tagging transformation is taken individually for each occurrence of
  "ComponentTypeLists" and prior to the COMPONENTS OF transformation specified by 25.5. However, as specified
  in 25.8 to 25.10, the automatic tagging transformation (if applied) is applied after the COMPONENTS OF transformation.
       NOTE – The effect of this is that the application of automatic tags is suppressed by tags textually present in the
       "ComponentTypeLists", but not by tags present in the "Type" following COMPONENTS OF.

  25.5      "Type" in the "COMPONENTS OF Type" notation shall be a sequence type. The "COMPONENTS OF Type"
  notation shall be used to define the inclusion, at this point in the list of components, of all the component types (of
  which there shall be at least one) of the referenced type, except for any extension marker and extension additions that
  may be present in the "Type". (Only the "RootComponentTypeList" of the "Type" in the "COMPONENTS OF Type" is
  included; extension markers and extension additions, if any, are ignored by the "COMPONENTS OF Type" notation.) Any
  subtype constraint applied to the referenced type is ignored by this transformation.
       NOTE – This transformation is logically completed prior to the satisfaction of the requirements in the following subclauses.

  25.6      The following subclauses each identify a series of occurrences of "ComponentType" in either the root or the
  extension additions or both. The rule of 25.6.1 shall apply to all such series.
  25.6.1  Where there are one or more consecutive occurrences of "ComponentType" that are all marked OPTIONAL or
  DEFAULT, the tags of those "ComponentType"s and of any immediately following component type in the series shall be
  distinct (see 31.2). If automatic tagging was selected, the requirement that tags be distinct applies only after automatic
  tagging has been performed, and will always be satisfied.
  25.6.2      Subclause 25.6.1 shall apply to the series of "ComponentType"s in the root.
  25.6.3 Subclause 25.6.1 shall apply to the complete series of "ComponentType"s in the root or in the extension
  additions, in the textual order of their occurrence in the type definition (ignoring all version brackets and ellipsis
  notation). (See also 52.7.)
  25.7      When the third or fourth alternative of "ComponentTypeLists" is used, all "ComponentType"s in extension
  additions shall have tags which are distinct from the tags of the textually following "ComponentType"s up to and
  including the first such "ComponentType" that is not marked OPTIONAL or DEFAULT in the trailing
  "RootComponentTypeList", if any. (See also 52.7.)
  25.8     The automatic tagging transformation of an occurrence of "ComponentTypeLists" is logically performed after
  the transformation specified by 25.5, but only if 25.3 determines that it shall apply to that occurrence of
  "ComponentTypeLists". Automatic tagging transformation impacts each "ComponentType" of the
  "ComponentTypeLists" by replacing the "Type" originally in the "NamedType" production with a replacement
  "TaggedType" occurrence specified in 25.10.
  25.9   If automatic tagging is in effect and the "ComponentType"s in the extension root have no tags, then no
  "ComponentType" within the "ExtensionAdditionList" shall be a textually tagged type.
  25.10       If automatic tagging is in effect, the replacement "TaggedType" is specified as follows:
              a)   the replacement "TaggedType" notation uses the "Tag Type" alternative;
              b)   the "Class" of the replacement "TaggedType" is empty (i.e., tagging is context-specific);
              c)   the "ClassNumber" in the replacement "TaggedType" is tag value zero for the first "ComponentType" in
                   the "RootComponentTypeList", one for the second, and so on, proceeding with increasing tag numbers;
              d)   the "ClassNumber" in the replacement "TaggedType" of the first "ComponentType" in the
                   "ExtensionAdditionList" is zero if the "RootComponentTypeList" is missing, else it is one greater than
                   the largest "ClassNumber" in the "RootComponentTypeList", with the next "ComponentType" in the
                   "ExtensionAdditionList" having a "ClassNumber" one greater than the first, and so on, proceeding with
                   increasing tag numbers;

            e)   the "Type" in the replacement "TaggedType" is the original "Type" being replaced.
     NOTE 1 – The rules governing specification of implicit tagging or explicit tagging for replacement "TaggedType"s are provided
     by 31.2.7. Automatic tagging is always implicit tagging unless the "Type" is a choice type or an open type notation, or a
     "DummyReference" (see Rec. ITU-T X.683 | ISO/IEC 8824-4, 8.3), in which case it is explicit tagging.
     NOTE 2 – Once 25.8 is satisfied, the tags of the components are completely determined, and are not modified even when the
     sequence type is referenced in the definition of a component within another "ComponentTypeLists" for which automatic tagging
     transformation applies. Thus, in the following case:
            T ::= SEQUENCE { a         Ta,    b     Tb,   c    Tc }
            E ::= SEQUENCE { f1        E1,    f2    T,    f3   E3 }
     automatic tagging applied to the components of E never affects the tags attached to components a, b and c of T, whatever the
     tagging environment of T. If T is defined in an automatic tagging environment and E is not in an automatic tagging environment,
     automatic tagging is still applied to components a, b and c of T.
     NOTE 3 – When a sequence type appears as the "Type" in "COMPONENTS OF Type", each occurrence of "ComponentType" in it
     is duplicated by the application of 25.5 prior to the possible application of automatic tagging to the referencing sequence type.
     Thus, in the following case:
            T ::= SEQUENCE { a        Ta,    b    SEQUENCE { b1     T1,   b2    T2,   b3   T3},    c Tc }
            W ::= SEQUENCE { x        Wx,    COMPONENTS OF      T, y    Wy }
     the tags of a, b, and c within T need not be the same as the tags of a, b, and c within W if W has been defined in an automatic
     tagging environment, but the tags of b1, b2 and b3 are the same in both T and W. In other words, the automatic tagging
     transformation is only applied once to a given "ComponentTypeLists".
     NOTE 4 – Subtyping has no impact on automatic tagging.
     NOTE 5 – When automatic tagging is in place, insertion of new components at any location other than the extension insertion
     point (see 3.8.35) may result in changes to other components due to the side effect of modifying the tags thus causing
     interworking problems with an older version of the specification.

  25.11     If OPTIONAL or DEFAULT are present, the corresponding value may be omitted from a value of the new type.
  25.12    If DEFAULT occurs, the omission of a value for that type shall be exactly equivalent to the insertion of the
  value defined by "Value", which shall be a value notation for a value of the type defined by "Type" in the
  "NamedType" production sequence.
  25.13     The value corresponding to an "ExtensionAdditionGroup" (all components together) is optional. However, if
  such a value is present, then the value corresponding to the components within the bracketed "ComponentTypeList" that
  are not marked OPTIONAL or DEFAULT shall be present.
  25.14     The "identifier"s in all "NamedType" production sequences of the "ComponentTypeLists" (together with
  those obtained by expansion of COMPONENTS OF) shall all be distinct.
  25.15     A value for a given extension addition type shall not be specified unless there are values specified for all
  extension addition types not marked OPTIONAL or DEFAULT that lie logically between the extension addition type and
  the extension root.
     NOTE 1 – Where the type has grown from the extension root (version 1) through version 2 to version 3 by the addition of
     extension additions, the presence in an encoding of any addition from version 3 requires the presence of an encoding of all
     additions in version 2 that are not marked OPTIONAL or DEFAULT.
     NOTE 2 – "ComponentType"s that are extension additions but not contained within an "ExtensionAdditionGroup" should always
     be encoded if they are not marked OPTIONAL or DEFAULT, except when the abstract value is being relayed from a sender that is
     using an earlier version of the abstract syntax in which the "ComponentType" is not defined.
     NOTE 3 – Use of the "ExtensionAdditionGroup" production is recommended because:
             a)    it can result in more compact encodings depending on the encoding rules (e.g., PER);
             b) the syntax is more precise in that it clearly indicates that a value of a type defined in the "ExtensionAdditionList"
                  and not marked OPTIONAL or DEFAULT should always be present in an encoding if the extension addition group in
                  which it is defined is encoded (compare with Note 1);
             c)    the syntax makes it clear which types in an "ExtensionAdditionList" must as a group be supported by an
             application.

  25.16     A "VersionNumber" shall be used only if all "ExtensionAdditions"s and "ExtensionAdditionAlternatives",
  within the module are "ExtensionAdditionGroup"s or "ExtensionAdditionAlternativesGroup"s with "VersionNumber"s.
  The "number" in each "VersionNumber" of an "ExtensionAdditionGroup" shall be greater than or equal to two, and
  shall be greater than the "number" in any preceding "ExtensionAdditionGroup" within an insertion point.
     NOTE 1 – The convention used here is that the specification with no extension addition groups is version 1, thus the first added
     extension addition group will have a number greater than or equal to 2. Where a single "ExtensionAddition" is needed for an
     "ExtensionAdditions", an "ExtensionAdditionGroup" can be used with a single "ExtensionAddition".
     NOTE 2 – The restrictions on use of "VersionNumber" apply only within a single module and impose no constraints on imported
     types.

  25.17     All sequence types have a tag which is universal class, number 16.

       NOTE – Sequence-of types have the same tag as sequence types (see 26.2).

  25.18  The notation for defining a value of a sequence type shall be "SequenceValue", or when used as an
  "XMLValue", "XMLSequenceValue". These productions are:
                   SequenceValue ::=
                       "{" ComponentValueList "}"
                   |   "{" "}"
                   ComponentValueList ::=
                      NamedValue
                   |  ComponentValueList "," NamedValue
                   XMLSequenceValue ::=
                     XMLComponentValueList
                   | empty
                   XMLComponentValueList ::=
                     XMLNamedValue
                   | XMLComponentValueList XMLNamedValue
  25.19      The "{" "}" or "empty" notation shall only be used if:
             a)    all "ComponentType" sequences in the "SequenceType" are marked DEFAULT or OPTIONAL, and all
                   values are omitted; or
             b)    the type notation was SEQUENCE{}.
  25.20    There shall be one "NamedValue" or "XMLNamedValue" for each "NamedType" in the "SequenceType"
  which is not marked OPTIONAL or DEFAULT, and the values shall be in the same order as the corresponding
  "NamedType" sequences.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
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

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/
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

/- RFC text (verbatim):
X.680 8.4:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/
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

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/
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

/- States no RFC rule: the primitive kind of a schema. -/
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

/- RFC text (verbatim):
X.690 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.

X.690 8.3.2:
  8.3.2      If the contents octets of an integer value encoding consist of more than one octet, then the bits of the first octet and
  bit 8 of the second octet:
               a)    shall not all be ones; and
               b)    shall not all be zero.
                    NOTE – These rules ensure that an integer value is always encoded in the smallest possible number of octets.
-/
/-- X.690 8.3.1 and 8.3.2: at least one octet; with more than one, the first
octet and bit 8 of the second are neither all ones nor all zeros. -/
def IntegerContentOk (c : Bytes) : Prop :=
  c ≠ [] ∧
  ∀ a b rest, c = a :: b :: rest →
    ¬ (a.toNat = 0xFF ∧ b.toNat ≥ 0x80) ∧ ¬ (a.toNat = 0 ∧ b.toNat < 0x80)

/- RFC text (verbatim):
X.690 8.3.3:
  8.3.3      The contents octets shall be a two's complement binary number equal to the integer value, and consisting of bits 8
  to 1 of the first octet, followed by bits 8 to 1 of the second octet, followed by bits 8 to 1 of each octet in turn up to and including
  the last octet of the contents octets.
        NOTE – The value of a two's complement binary number is derived by numbering the bits in the contents octets, starting with bit 1 of
        the last octet as bit zero and ending the numbering with bit 8 of the first octet. Each bit is assigned a numerical value of 2N, where N is
        its position in the above numbering sequence. The value of the two's complement binary number is obtained by summing the numerical
        values assigned to each bit for those bits which are set to one, excluding bit 8 of the first octet, and then reducing this v alue by the
        numerical value assigned to bit 8 of the first octet if that bit is set to one.
-/
/-- X.690 8.3.3: the contents as a two's complement binary number. -/
def twosComplement (c : Bytes) : Int :=
  match c with
  | [] => 0
  | a :: _ =>
    (bigEndian c : Int) - (if a.toNat ≥ 128 then (2 : Int) ^ (8 * c.length) else 0)

/- States no RFC rule: the bits of an octet, bit 8 first. -/
/-- Bits 8 to 1 of an octet, bit 8 first. -/
def octetBits (b : UInt8) : List Bool :=
  [7, 6, 5, 4, 3, 2, 1, 0].map (fun i => b.toNat / 2 ^ i % 2 == 1)

/- RFC text (verbatim):
X.690 8.6.2:
  8.6.2        The contents octets for the primitive encoding shall contain an initial octet followed by zero, one or more subsequent
  octets.

X.690 11.2:
  11.2        Unused bits
  11.2.1      Each unused bit in the final octet of the encoding of a bit string value shall be set to zero.
  11.2.2 Where Rec. ITU-T X.680 | ISO/IEC 8824-1, 22.7, applies, the bitstring shall have all trailing 0 bits removed before
  it is encoded.
       NOTE 1 – In the case where a size constraint has been applied, the abstract value delivered by a decoder to the application will be one
       of those satisfying the size constraint and differing from the transmitted value only in the number of trailing 0 bits.
       NOTE 2 – If a bitstring value has no 1 bits, then an encoder shall encode the value with a length of 1 and an initial octet set to 0.
-/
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

/- RFC text (verbatim):
X.690 8.19.2:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.
-/
/-- One subidentifier's octets (X.690 8.19.2): bit 8 is zero on the last
octet and one on every other, and the leading octet is not 80 hex (fewest
octets). -/
def SubidGroup (g : Bytes) : Prop :=
  ∃ init last, g = init ++ [last] ∧ last.toNat < 128 ∧
    (∀ x, x ∈ init → x.toNat ≥ 128) ∧ (∀ h, g.head? = some h → h.toNat ≠ 0x80)

/- RFC text (verbatim):
X.690 8.19.4:
  8.19.4 The numerical value of the first subidentifier is derived from the values of the first two object identifier components
  in the object identifier value being encoded, using the formula:

                                                                 (X*40) + Y
  where X is the value of the first object identifier component and Y is the value of the second object identifier component.
       NOTE – This packing of the first two object identifier components recognizes that only three values are allocated from the root node,
       and at most 39 subsequent values from nodes reached by X = 0 and X = 1.

X.680 32:
  32         Notation for the object identifier type
  32.1       The object identifier type (see 3.8.54) shall be referenced by the notation "ObjectIdentifierType":
                   ObjectIdentifierType ::=
                        OBJECT IDENTIFIER

  32.2       This type has a tag which is universal class, number 6.
  32.3  The value notation for an object identifier shall be "ObjectIdentifierValue", or when used as an "XMLValue",
  "XMLObjectIdentifierValue". These productions are:
                   ObjectIdentifierValue ::=
                       "{" ObjIdComponentsList "}"
                   |   "{" DefinedValue ObjIdComponentsList "}"
                   ObjIdComponentsList ::=
                       ObjIdComponents
                   |   ObjIdComponents ObjIdComponentsList
                   ObjIdComponents ::=
                       NameForm
                   |   NumberForm
                   |   NameAndNumberForm
                   |   DefinedValue
                   NameForm ::= identifier
                   NumberForm ::= number | DefinedValue
                   NameAndNumberForm ::=
                      identifier "(" NumberForm ")"
                   XMLObjectIdentifierValue ::=
                     XMLObjIdComponentList
                   XMLObjIdComponentList ::=
                     XMLObjIdComponent
                   | XMLObjIdComponent & "." & XMLObjIdComponentList
                   XMLObjIdComponent ::=
                     NameForm
                   | XMLNumberForm
                   | XMLNameAndNumberForm

                   XMLNumberForm ::= number
                   XMLNameAndNumberForm ::=
                     identifier & "(" & XMLNumberForm & ")"
  32.4      The "valuereference" in "DefinedValue" of "NumberForm" shall be of type integer, and assigned a non-
  negative value.
  32.5       The "valuereference" in "DefinedValue" of "ObjectIdentifierValue" shall be of type object identifier.
  32.6      The "DefinedValue" of "ObjIdComponents" shall be of type relative object identifier, and shall identify an
  ordered set of arcs from some starting node in the object identifier tree to some later node in the object identifier tree.
  The starting node is identified by the earlier "ObjIdComponents"s, and later "ObjIdComponents"s (if any) identify arcs
  from the later node. The starting node is required to be neither the root, nor a node immediately beneath the root.
     NOTE – A relative object identifier value has to be associated with a specific object identifier value so as to unambiguously
     identify an object. Object identifier values are required (see 32.11) to have at least two components. This is why there is a
     restriction on the starting node.

  32.7       The "NameForm" shall be used only for those object identifier components whose numeric value and
  identifier are specified in Rec. ITU-T X.660 | ISO/IEC 9834-1, Annex A (see also Annex F of this Recommendation |
  International Standard), and shall be one of the identifiers specified in Rec. ITU-T X.660 | ISO/IEC 9834-1, Annexes A
  to C.
     NOTE – Where the "NameForm" is allowed, the use of the "NameAndNumberForm" instead has been recommended in some
     circumstances by Rec. ITU-T X.660 | ISO/IEC 9834-1, A.1.2.

  32.8      Where Rec. ITU-T X.660 | ISO/IEC 9834-1 specifies synonymous identifiers, synonyms may be used under
  conditions established when the synonym was registered in accordance with Rec. ITU-T X.660 | ISO/IEC 9834-1.
  Where the same name is both an identifier specified in Rec. ITU-T X.660 | ISO/IEC 9834-1 and an ASN.1 value
  reference within the module containing the "NameForm", the name within the object identifier value shall be treated as
  an Rec. ITU-T X.660 | ISO/IEC 9834-1 identifier.
  32.9      The "number" in the "NumberForm" and "XMLNumberForm" shall be the numeric value assigned to the
  object identifier component.
  32.10    There is flexibility in the "identifier"s that can be used in the "NameAndNumberForm" and
  "XMLNameAndNumberForm" beneath the three top-level arcs. These identifiers are not included in encodings, and
  may change over time. This is in recognition that the names of organizations can change. Identifiers for arcs should
  normally be agreed between the Registration Authority responsible for the node above an arc, and the Registration
  Authority to which responsibility for subsequent arcs has been assigned.
     NOTE – The Registration Authorities responsible for arcs beneath the three top-level arcs are identified in Rec. ITU-T X.660 |
     ISO/IEC 9834-1.

  32.11      The semantics associated with an object identifier value are specified in Rec. ITU-T X.660 | ISO/IEC 9834-1.
     NOTE – Rec. ITU-T X.660 | ISO/IEC 9834-1 requires that an object identifier value shall contain at least two arcs.

  32.12     The significant part of the object identifier component is the "NameForm" or "NumberForm" or
  "XMLNumberForm" which it reduces to, and which provides the numeric value for the object identifier component.
  Except for the arcs specified in Rec. ITU-T X.660 | ISO/IEC 9834-1, Annexes A to C (see also Annex F of this
  Recommendation | International Standard), the numeric value of the object identifier component is always present in an
  instance of object identifier value notation.
  32.13      Where the "ObjectIdentifierValue" includes a "DefinedValue" for an object identifier value, the list of object
  identifier components to which it refers is prefixed to the components explicitly present in the value.
     NOTE – Rec. ITU-T X.660 | ISO/IEC 9834-1 recommends that whenever an object identifier value is assigned to identify an
     object, an object descriptor value is also assigned.

  EXAMPLES
  With identifiers assigned as specified in Rec. ITU-T X.660 | ISO/IEC 9834-1, the values:
  { iso standard 8571 application-context (1) }
  and
  { 1 0 8571 1 }

  would each identify an object, application-context, defined in ISO 8571, as would
  iso.standard.8571.application-context(1)

  and

  1.0.8571.1

  in an "XMLObjectIdentifierValue".
  With the following additional definition:
  ftam OBJECT IDENTIFIER ::= { iso standard 8571 }

  the following value is equivalent to those above:
  { ftam application-context(1) }
-/
/-- The first two arcs from the first subidentifier (X.690 8.19.4: the first
subidentifier is X*40 + Y; X.680 32 and X.660: the first arc is 0, 1 or 2, and
the second arc is below 40 when the first is 0 or 1). -/
def firstArcs (v : Nat) : List Nat :=
  if v < 40 then [0, v] else if v < 80 then [1, v - 40] else [2, v - 80]

/- RFC text (verbatim):
X.690 8.19.2:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.
-/
/-- OBJECT IDENTIFIER contents (X.690 8.19.2 to 8.19.5): one or more
subidentifiers concatenated; the first gives the first two arcs, each later
one is the next arc. -/
def OidContent (c : Bytes) (arcs : List Nat) : Prop :=
  ∃ g gs, c = (g :: gs).flatten ∧ (∀ x, x ∈ g :: gs → SubidGroup x) ∧
    arcs = firstArcs (base128Value g) ++ gs.map base128Value

/- RFC text (verbatim):
X.690 8.23.10:
  8.23.10 For the UTF8String type, the octet string shall contain the octets specified in ISO/IEC 10646, Annex D. Announcers
  and escape sequences shall not be used, and each character shall be encoded in the smallest number of octets available for that
  character.

RFC 3629 3:
  3.  UTF-8 definition

     UTF-8 is defined by the Unicode Standard [UNICODE].  Descriptions and
     formulae can also be found in Annex D of ISO/IEC 10646-1 [ISO.10646]

     In UTF-8, characters from the U+0000..U+10FFFF range (the UTF-16
     accessible range) are encoded using sequences of 1 to 4 octets.  The
     only octet of a "sequence" of one has the higher-order bit set to 0,
     the remaining 7 bits being used to encode the character number.  In a
     sequence of n octets, n>1, the initial octet has the n higher-order
     bits set to 1, followed by a bit set to 0.  The remaining bit(s) of
     that octet contain bits from the number of the character to be
     encoded.  The following octet(s) all have the higher-order bit set to
     1 and the following bit set to 0, leaving 6 bits in each to contain
     bits from the character to be encoded.

     The table below summarizes the format of these different octet types.
     The letter x indicates bits available for encoding bits of the
     character number.

     Char. number range  |        UTF-8 octet sequence
        (hexadecimal)    |              (binary)
     --------------------+---------------------------------------------
     0000 0000-0000 007F | 0xxxxxxx
     0000 0080-0000 07FF | 110xxxxx 10xxxxxx
     0000 0800-0000 FFFF | 1110xxxx 10xxxxxx 10xxxxxx
     0001 0000-0010 FFFF | 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx

     Encoding a character to UTF-8 proceeds as follows:

     1.  Determine the number of octets required from the character number
         and the first column of the table above.  It is important to note
         that the rows of the table are mutually exclusive, i.e., there is
         only one valid way to encode a given character.

     2.  Prepare the high-order bits of the octets as per the second
         column of the table.

     3.  Fill in the bits marked x from the bits of the character number,
         expressed in binary.  Start by putting the lowest-order bit of
         the character number in the lowest-order position of the last
         octet of the sequence, then put the next higher-order bit of the
         character number in the next higher-order position of that octet,
         etc.  When the x bits of the last octet are filled in, move on to
         the next to last octet, then to the preceding one, etc. until all
         x bits are filled in.

     The definition of UTF-8 prohibits encoding character numbers between
     U+D800 and U+DFFF, which are reserved for use with the UTF-16
     encoding form (as surrogate pairs) and do not directly represent
     characters.  When encoding in UTF-8 from UTF-16 data, it is necessary
     to first decode the UTF-16 data to obtain character numbers, which
     are then encoded in UTF-8 as described above.  This contrasts with
     CESU-8 [CESU-8], which is a UTF-8-like encoding that is not meant for
     use on the Internet.  CESU-8 operates similarly to UTF-8 but encodes
     the UTF-16 code values (16-bit quantities) instead of the character
     number (code point).  This leads to different results for character
     numbers above 0xFFFF; the CESU-8 encoding of those characters is NOT
     valid UTF-8.

     Decoding a UTF-8 character proceeds as follows:

     1.  Initialize a binary number with all bits set to 0.  Up to 21 bits
         may be needed.

     2.  Determine which bits encode the character number from the number
         of octets in the sequence and the second column of the table
         above (the bits marked x).

     3.  Distribute the bits from the sequence to the binary number, first
         the lower-order bits from the last octet of the sequence and
         proceeding to the left until no x bits are left.  The binary
         number is now equal to the character number.

     Implementations of the decoding algorithm above MUST protect against
     decoding invalid sequences.  For instance, a naive implementation may
     decode the overlong UTF-8 sequence C0 80 into the character U+0000,
     or the surrogate pair ED A1 8C ED BE B4 into U+233B4.  Decoding
     invalid sequences may have security consequences or cause other
     problems.  See Security Considerations (Section 10) below.
-/
/-- The UTF-8 octets of a scalar value in the smallest number of octets
(X.690 8.23.10; ISO/IEC 10646 Annex D, the same form as RFC 3629 3). -/
def utf8Encode (ch : Nat) : List Nat :=
  if ch < 0x80 then [ch]
  else if ch < 0x800 then [0xC0 + ch / 64, 0x80 + ch % 64]
  else if ch < 0x10000 then [0xE0 + ch / 4096, 0x80 + ch / 64 % 64, 0x80 + ch % 64]
  else [0xF0 + ch / 262144, 0x80 + ch / 4096 % 64, 0x80 + ch / 64 % 64, 0x80 + ch % 64]

/- RFC text (verbatim):
ECMA-35 13.2.1:
   13.2.1     Indication of type
              The first, or only, byte that follows the ESCAPE character in an escape sequence shall indicate the type of the
              escape sequence. The number of the code table column from which the bit combination of this byte is taken shall
              identify the type in accordance with the table 3.a. Each type of escape sequence shall be used for the purpose
              shown in table 3.a or in table 3.b.
                             Table 3.a - Types of escape sequence and corresponding indicators

                   Column No.           Type                            Function represented

                 00 and 01                 -        (shall not be used)
                 02                      nF         (see table 3.b)
                 03                      Fp         Private control function (see 6.5.3)
                 04 and 05                Fe        Control function in the C1 set (see 6.4.3)
                 06 and 07                Fs        Standardized single control function (see 6.5.1)
                 except 07/15

              In escape sequences of types Fp, Fe, and Fs the second byte (the type-indicator) shall also be the Final Byte. The
              notations Fp, Fe, and Fs respectively are also used when referring to the coded representations of control
              functions.
              The type "nF" in the above table indicates escape sequences of the series of types whose names are of the form
              nF where n may take any value from 0 to 15, as listed in table 3.b. Such escape sequences shall be of the form
              ESC I .. F where the notation ".." indicates that more than one Intermediate Byte may appear in the sequence.

X.690 8.23.5.3:
  8.23.5.3 Certain character string types shall not contain explicit escape sequences in their encodings; in all other cases, any
  escape sequence allowed by 8.23.5.1 can appear at any time, including at the start of the encoding. Table 3 lists the types for
  which explicit escape sequences are allowed.
-/
/-- ISO/IEC 2022 13.1 (ECMA-35): an escape sequence consists of ESC,
zero or more intermediate octets 02/00 to 02/15, and a final octet 03/00
to 07/14. A lone ESC character is not an escape sequence. ISO-IR 1 NULL
permits insertion or removal anywhere, so NUL fill cannot hide a sequence. -/
def NoEscapeSequence (chars : List Nat) : Prop :=
  ¬ ∃ pre intermediates final post,
    chars.filter (· ≠ 0) = pre ++ [0x1B] ++ intermediates ++ [final] ++ post ∧
    (∀ i, i ∈ intermediates → 0x20 ≤ i ∧ i ≤ 0x2F) ∧
    0x30 ≤ final ∧ final ≤ 0x7E

/- RFC text (verbatim):
ECMA-48 5.3:
  5.3    Elements of the C1 set
         These control functions are represented
         a) in a 7-bit code by 2-character escape sequences of the form ESC Fe, where ESC is represented by bit
            combination 01/11 and Fe is represented by a bit combination from 04/00 to 05/15;
                                                 - 9 -

  b) in an 8-bit code by bit combinations from 08/00 to 09/15; however, when the announcer sequence ESC
     02/00 04/06 according to Standard ECMA-35 is used, the control functions of the C1 set are represented
     by ESC Fe sequences as in a 7-bit code.
  The definitions and the coded representations of the control functions are specified in 8.3 (see also table 2a
  and table 2b).
  The unallocated bit combinations are reserved for future standardization and shall not be used. For the bit
  combinations 04/04 (see table 2a) and 08/04 (see table 2b) see F.8.2 in annex F.
  The 3-character escape sequences designating and invoking this C1 set are ESC 02/06 04/00 and ESC
  02/02 F.
  NOTE
  The use of these escape sequences implies that all control characters of this C1 set must be implemented.
  Table 2a - Bit combinations representing Fe for the control functions of the C1 set in the 7-bit code

                                                    Column number
                        Row number
                                                  04                  05
                              00                  --                 DCS
                              01                  --                 PU1
                              02                 BPH                 PU2
                              03                 NBH                 STS
                              04                  --                 CCH
                              05                 NEL                 MW
                              06                 SSA                 SPA
                              07                 ESA                 EPA
                              08                 HTS                 SOS
                              09                 HTJ                  --
                              10                 VTS                 SCI
                              11                 PLD                 CSI
                              12                 PLU                  ST
                              13                  RI                 OSC
                              14                 SS2                 PM
                              15                 SS3                 APC
                                                      - 10 -

            Table 2b - Bit combinations representing the control functions of the C1 set in an 8-bit code

                                                          Column number
                                Row number
                                                        08                  09
                                    00                  --                 DCS
                                    01                  --                 PU1
                                    02                 BPH                 PU2
                                    03                 NBH                 STS
                                    04                  --                 CCH
                                    05                 NEL                 MW
                                    06                 SSA                 SPA
                                    07                 ESA                 EPA
                                    08                 HTS                 SOS
                                    09                 HTJ                  --
                                    10                 VTS                 SCI
                                    11                 PLD                 CSI
                                    12                 PLU                  ST
                                    13                  RI                 OSC
                                    14                 SS2                 PM
                                    15                 SS3                 APC
-/
/-- The ISO/IEC 6429 representations of a C1 control function
(ECMA-48 5.3), padded to UCS characters by ISO/IEC 10646:2003 15. -/
def C1Representation (ch : Nat) (chars : List Nat) : Prop :=
  chars = [ch] ∨ chars = [0x1B, ch - 0x40]

/- RFC text (verbatim):
ECMA-48 5.6:
  5.6     Control strings
          A control string is a string of bit combinations which may occur in the data stream as a logical entity for
          control purposes. A control string consists of an opening delimiter, a command string or a character string,
          and a terminating delimiter, the STRING TERMINATOR (ST).
          A command string is a sequence of bit combinations in the range 00/08 to 00/13 and 02/00 to 07/14.
          A character string is a sequence of any bit combination, except those representing START OF STRING
          (SOS) or STRING TERMINATOR (ST).
          The interpretation of the command string or the character string is not defined by this Standard, but instead
          requires prior agreement between the sender and the recipient of the data.
          The opening delimiters defined in this Standard are
          a) APPLICATION PROGRAM COMMAND                  (APC)
          b) DEVICE CONTROL STRING                        (DCS)
          c) OPERATING SYSTEM COMMAND                     (OSC)
          d) PRIVACY MESSAGE                              (PM)
          e) START OF STRING                              (SOS)

ECMA-48 8.3.109:
  8.3.109   SCI - SINGLE CHARACTER INTRODUCER
            Notation: (C1)
            Representation: 09/10 or ESC 05/10
            SCI and the bit combination following it are used to represent a control function or a graphic character.
            The bit combination following SCI must be from 00/08 to 00/13 or 02/00 to 07/14. The use of SCI is
            reserved for future standardization.
-/
/-- A command-string octet, also the octet following SCI
(ECMA-48 5.6 and 8.3.109). -/
def IsCommandOctet (ch : Nat) : Prop :=
  (0x08 ≤ ch ∧ ch ≤ 0x0D) ∨ (0x20 ≤ ch ∧ ch ≤ 0x7E)

/- RFC text (verbatim):
X.690 8.23.9:
  8.23.9     The C0 and C1 control functions of ISO/IEC 6429 may be used with the following exceptions.
     NOTE 1 – The effect of this subclause is to allow the useful control functions such as LF, CR, TAB, etc., while forbidding the use of
     escapes to other character sets.
     NOTE 2 – The C0 and C1 control functions are each encoded in two octets for BMPString and four for UniversalString.
          a) Announcer escape sequences defined in ISO/IEC 2022 shall not be used.
                      NOTE 3 – The assumed character coding environment is ISO/IEC 10646.
          b) Designating or identifying escape sequences defined in ISO/IEC 2022 shall not be used, including the identifying escape
                sequences permitted by ISO/IEC 10646, 17.2 and 17.4.
                      NOTE 4 – ASN.1 allows the use of the PermittedAlphabet subtype notation to select the set of allowed characters.
                      PermittedAlphabet is also used to select the level of implementation of ISO/IEC 10646. BMPString is always used
                      for the two-octet form and UniversalString for the four-octet form.
          c) Invoking escape sequence or control sequences of ISO/IEC 2022 shall not be used, such as SHIFT IN (SI), SHIFT OUT
                (SO), or LOCKING SHIFT FOR G3 (SS3)
          d) The coding shall conform to ISO/IEC 10646 and remain in that code set.
          e) Control sequences for identifying subsets of graphic characters according to ISO/IEC 10646, 16.3, shall not be used.
                      NOTE 5 – ASN.1 applications use subtyping to indicate subsets of the graphic characters of ISO/IEC 10646 and to
                      select the ISO/IEC 10646 cells that correspond to the control characters of ISO/IEC 6429.
          f) The escape sequences of ISO/IEC 10646, 16.5, shall not be used to switch to ISO/IEC 2022 codes.

ECMA-48 5.3:
  5.3    Elements of the C1 set
         These control functions are represented
         a) in a 7-bit code by 2-character escape sequences of the form ESC Fe, where ESC is represented by bit
            combination 01/11 and Fe is represented by a bit combination from 04/00 to 05/15;
                                                 - 9 -

  b) in an 8-bit code by bit combinations from 08/00 to 09/15; however, when the announcer sequence ESC
     02/00 04/06 according to Standard ECMA-35 is used, the control functions of the C1 set are represented
     by ESC Fe sequences as in a 7-bit code.
  The definitions and the coded representations of the control functions are specified in 8.3 (see also table 2a
  and table 2b).
  The unallocated bit combinations are reserved for future standardization and shall not be used. For the bit
  combinations 04/04 (see table 2a) and 08/04 (see table 2b) see F.8.2 in annex F.
  The 3-character escape sequences designating and invoking this C1 set are ESC 02/06 04/00 and ESC
  02/02 F.
  NOTE
  The use of these escape sequences implies that all control characters of this C1 set must be implemented.
  Table 2a - Bit combinations representing Fe for the control functions of the C1 set in the 7-bit code

                                                    Column number
                        Row number
                                                  04                  05
                              00                  --                 DCS
                              01                  --                 PU1
                              02                 BPH                 PU2
                              03                 NBH                 STS
                              04                  --                 CCH
                              05                 NEL                 MW
                              06                 SSA                 SPA
                              07                 ESA                 EPA
                              08                 HTS                 SOS
                              09                 HTJ                  --
                              10                 VTS                 SCI
                              11                 PLD                 CSI
                              12                 PLU                  ST
                              13                  RI                 OSC
                              14                 SS2                 PM
                              15                 SS3                 APC
                                                      - 10 -

            Table 2b - Bit combinations representing the control functions of the C1 set in an 8-bit code

                                                          Column number
                                Row number
                                                        08                  09
                                    00                  --                 DCS
                                    01                  --                 PU1
                                    02                 BPH                 PU2
                                    03                 NBH                 STS
                                    04                  --                 CCH
                                    05                 NEL                 MW
                                    06                 SSA                 SPA
                                    07                 ESA                 EPA
                                    08                 HTS                 SOS
                                    09                 HTJ                  --
                                    10                 VTS                 SCI
                                    11                 PLD                 CSI
                                    12                 PLU                  ST
                                    13                  RI                 OSC
                                    14                 SS2                 PM
                                    15                 SS3                 APC

ECMA-48 9:
  9       Transformation between 7-bit and 8-bit coded representations
          The control functions defined in this Standard can be coded in a 7-bit code as well as in an 8-bit code; both
          forms of coded representation are equivalent and in accordance with Standard ECMA-35.
          However, when data containing these control functions are transformed from a 7-bit to an 8-bit coded
          representation or vice versa, the transformation algorithm specified in Standard ECMA-35 may produce
          results which are formally in disagreement with this Standard.
          In order to make allowance for such unintended but unavoidable deviations, the formal rules are extended in
          the manner described below.
          In an 8-bit code, the bit combinations of columns 10 to 15 are permitted to represent
          − Parameter Bytes, Intermediate Bytes, and Final Bytes of a control sequence
          − the contents of the command string or the character string as part of a control string (see 5.6)
                                                  - 75 -

  − the operand of a single-shift control function.
  In these situations, the bit combinations in the range 10/00 to 15/14 shall have the same meanings as the
  corresponding bit combinations in the range 02/00 to 07/14.
  In a 7-bit code, the control functions SHIFT-OUT (SO) and SHIFT-IN (SI) are permitted to occur
  − between the CONTROL SEQUENCE INTRODUCER (CSI) and the Final Byte of a control sequence,
  − between the opening delimiter of a control string and the STRING TERMINATOR (ST),
  − between a single-shift control function and its operand.
  SO and SI have no effect on the interpretation of a control sequence, a control string or the operand of a
  single-shift control function, but they may, indeed, affect the meanings of bit combinations following in the
  data stream.
  - 76 -
                                                          - 77 -

                                                        Annex A
                                                      (informative)

                                  Formator functions and editor functions
-/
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

/- RFC text (verbatim):
X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)

X.680 41:
  41        Definition of restricted character string types
  This clause defines types whose values are restricted to sequences of zero, one or more characters from some
  specified collection of characters. The notation for referencing a restricted character string type shall be
  "RestrictedCharacterStringType":
                 RestrictedCharacterStringType ::=
                      BMPString
                 |    GeneralString

                   |    GraphicString
                   |    IA5String
                   |    ISO646String
                   |    NumericString
                   |    PrintableString
                   |    TeletexString
                   |    T61String
                   |    UniversalString
                   |    UTF8String
                   |    VideotexString
                   |    VisibleString

  Each "RestrictedCharacterStringType" alternative is defined by specifying:
             a)    the tag assigned to the type; and
             b)    a name (e.g., NumericString) by which the type is referenced; and
             c)    the characters in the collection of characters used in defining the type, by reference to a table listing the
                   character graphics or by reference to a registration number in the ISO International Register of Coded
                   Character Sets (see ISO International Register of Coded Character Sets to be used with Escape
                   Sequences), or by reference to ISO/IEC 10646.

                                        Table 8 – List of restricted character string types

                                                   Universal         Defining registration numbera), table number,
         Name for referencing the type                                                                                     Notes
                                                 class number        or Rec. ITU-T X.680 | ISO/IEC 8824-1 clause

       UTF8String                                      12          Subclause 41.16
       NumericString                                   18          Table 9                                                (Note 1)
       PrintableString                                 19          Table 10                                               (Note 1)
       TeletexString (T61String)                       20          6, 87, 102, 103, 106, 107, 126, 144, 150, 153, 156,    (Note 2)
                                                                   164, 165, 168 + SPACE + DELETE
       VideotexString                                  21          1, 13, 72, 73, 87, 89, 102, 108, 126, 128, 129, 144,   (Note 3)
                                                                   150, 153, 164, 165, 168 + SPACE + DELETE
       IA5String                                       22          1, 6 + SPACE + DELETE
       GraphicString                                   25          All G sets + SPACE
       VisibleString (ISO646String)                    26          6 + SPACE
       GeneralString                                   27          All G and all C sets + SPACE + DELETE
       UniversalString                                 28          See 41.6
       BMPString                                       30          See 41.15

  a)      The defining registration numbers are listed in ISO International Register of Coded Character Sets to be used with Escape
          Sequences.
  NOTE 1 – The type-style, size, colour, intensity, or other display characteristics are not significant.
  NOTE 2 – Register entries 6 and 156 can be used instead of 102 and 103.
  NOTE 3 – The entries corresponding to these registration numbers provide the functionality of CCITT Rec. T.100 and Rec. ITU-
  T T.101.

X.680 41.6:
  41.6    The characters which can appear in the UniversalString type are any of the characters allowed by
  ISO/IEC 10646.

X.680 41.7:
  41.7       Use of this type invokes the conformance requirements specified in ISO/IEC 10646.
       NOTE – Clause 42 defines an ASN.1 module containing a number of subtypes of this type for the "Collections of graphics
       characters for subsets" defined in ISO/IEC 10646, Annex A.

X.680 41.16:
  41.16  UTF8String is synonymous with UniversalString at the abstract level and can be used wherever
  UniversalString is used (subject to rules requiring distinct tags) but has a different tag and is a distinct type.
       NOTE – The encoding of UTF8String used by BER and PER is different from that of UniversalString, and for most text will
       be less verbose.

X.680 2:
  2           Normative references
  The following Recommendations and International Standards contain provisions which, through reference in this text,
  constitute provisions of this Recommendation | International Standard. At the time of publication, the editions indicated
  were valid. All Recommendations and Standards are subject to revision, and parties to agreements based on this
  Recommendation | International Standard are encouraged to investigate the possibility of applying the most recent
  edition of the Recommendations and Standards listed below. Members of IEC and ISO maintain registers of currently
  valid International Standards. The Telecommunication Standardization Bureau of the ITU maintains a list of currently
  valid ITU-T Recommendations.
        NOTE – This Recommendation | International Standard is based on ISO/IEC 10646:2003 and the Unicode standard version
        3.2.0:2002. It cannot be applied using later versions of these two standards.
-/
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

/- RFC text (verbatim):
X.690 8.23.5:
  8.23.5 For restricted character strings apart from UniversalString, UTF8String and BMPString, the octet string shall
  contain the octets specified in ISO/IEC 2022 for encodings in an 8-bit environment, using the escape sequence and character
  codings registered in accordance with ISO/IEC 2375.

X.690 11.4:
  11.4      GeneralString values
  The encoding of values of the GeneralString type (and all other restricted character string types defined by reference to the
  International Register of Coded Character Sets) shall generate escape sequences to designate and invoke a new register entry
  only when the register entry for the character is not currently designated as the G0, G1, G2, G3, C0, or C1 set. All designations
  and invocations shall be into the smallest numbered G or C set for which there is an escape sequence defined in the entry of
  the International Register of Coded Character Sets to be used with Escape Sequences.
     NOTE 1 – For the purposes of the above clause, G0 is the smallest numbered G set, followed by G1, G2, and G3 in order. C0 is the
     smallest numbered C set, followed by C1.
     NOTE 2 – Each character in a character string value is associated with a particular entry in the International Register of Coded Character
     Sets.

X.690 7.4:
  7.4          No alternative encodings are permitted by the Canonical Encoding Rules or Distinguished Encoding Rules.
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

/- States no RFC rule: two decimal digits as characters. -/
/-- Two decimal digits as characters. -/
def digits2 (n : Nat) : List Nat := [0x30 + n / 10 % 10, 0x30 + n % 10]

/- States no RFC rule: four decimal digits as characters. -/
/-- Four decimal digits as characters. -/
def digits4 (n : Nat) : List Nat :=
  [0x30 + n / 1000 % 10, 0x30 + n / 100 % 10, 0x30 + n / 10 % 10, 0x30 + n % 10]

/- RFC text (verbatim):
X.680 46.3:
  46.3       The type is defined, using ASN.1, as follows:
             GeneralizedTime ::= [UNIVERSAL 24] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are either:

           a)   a specification of a calendar date followed by a local time of day, consisting of:
                1)   a string representing the calendar date, as specified in ISO 8601, 4.1.2.2 – Basic format); followed
                     by:
                        NOTE 1 – This specifies a four-digit representation of the year, a two-digit representation of the month and
                        a two-digit representation of the day, without use of separators.
                2) a string representing the time of day to an accuracy of one hour, one minute, one second, or
                fractions of a second (to any degree of accuracy), using either comma or full stop as the decimal sign (as
                specified in ISO 8601, 4.2.2.2 and 4.2.2.3 – Basic format); optionally followed by:
                3)   a decimal fraction of a minute if seconds are omitted, or a decimal fraction of an hour if minutes and
                     seconds are omitted (as specified in ISO 8601, 4.2.2.4); or
                        NOTE 2 – ISO 8601 specifies the use of either a comma or a full stop as the decimal sign. There are no
                        other separators present. It is recommended that in any given ASN.1 specification, either comma or full stop
                        be consistently used as the decimal sign.
           b)   a specification of a calendar date and a UTC time consisting of the characters in a) above followed by an
                upper-case letter Z; or
           c)   a specification of a calendar date, the local time, and the exact difference between local time of day and
                UTC as specified in ISO 8601, with the minutes component optionally omitted if the difference is an
                integral number of hours.
                        NOTE 3 – Early work on ASN.1 canonical encoding rules assumed that there was no actual concept of
                        accuracy, so that an abstract value that might be represented with a seconds component of 3.000 was
                        regarded as the same abstract value as one that was represented with a seconds component of 3, and forbade
                        the use of trailing zeros in canonical encoding fractional parts, and forbade the omission of seconds or
                        minutes and seconds. It also supported only the use of UTC time, not local time of day or local time of day
                        with a time difference component. This has not been changed in later editions of the ASN.1 standards, for
                        backwards compatibility. The TIME type (introduced into ASN.1 in 2004) recognizes that abstract values
                        can have an associated accuracy, and that (e.g.) the representations of seconds as 3.000 and 3 produces
                        different abstract values, and that local time of day and UTC specifications represent different abstract
                        values. The canonical encoding rules for TIME encode the full range of its abstract values, so use of TIME
                        may be preferred in new specifications to the use of GeneralizedTime.
           In case c), the part of the string formed as in case a) represents the local time of day (t1), and the (signed) time
                difference (t2) enables UTC to be determined. If t2 is positive, local time of day is ahead of UTC. We can
                thus determine UTC as:
           UTC is t1 − t2
  EXAMPLES
           Case a)
           "19851106210627.3"
           Local time of day 6 minutes, 27.3 seconds after 9 pm on 6 November 1985.
           Case b)
           "19851106210627.3Z"
           Coordinated universal time as above.
           Case c)
           "19851106210627.3-0500"
          Local time of day as in example a), with a coordinated universal time of 6 minutes, 27.3 seconds after 2 am on
-/
/-- Gregorian leap years (ISO 8601, which X.680 46.3 and 47 follow). -/
def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/- States no RFC rule: Gregorian month lengths (ISO 8601, not on disk), used by ValidDate. -/
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeap y then 29 else 28
  | _ => 0

/- RFC text (verbatim):
X.680 46.2:
  46.2       The type consists of a calendar date, together with:
             a)    a local time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   an accuracy of:
                   1)   hours, minutes, and seconds (or seconds and fractions of a second to any number of decimal places);
                        or
                   2)   hours and minutes (or minutes and fractions of a minute to any number of decimal places); or
                   3)   hours (or hours and fractions of an hour to any number of decimal places); or
             b)    a UTC time of day, including midnight at the start of a day, but excluding midnight at the end of a day, to
                   any of the accuracies listed in a) above; or
             c)    a local time of day as specified in a) above, together with the difference between local time of day and
                   UTC.
                  NOTE – The time difference component is positive if the local time of day is ahead of UTC.

X.680 47.2:
  47.2       The type consists of values representing:
             a)   calendar date; and
             b)   time to a precision of one minute or one second; and
             c)   (optionally) a local time of day differential from coordinated universal time.
-/
/-- A calendar date (X.680 46.2, 47.2 a)). -/
def ValidDate (y m d : Nat) : Prop := 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m

/- RFC text (verbatim):
X.680 47.3:
  47.3       The type is defined, using ASN.1, as follows:
             UTCTime ::= [UNIVERSAL 23] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are the juxtaposition of:
             a)   the six digits YYMMDD where YY is the two low-order digits of the Christian year, MM is the month
                  (counting January as 01), and DD is the day of the month (01 to 31); and
             b)   either:
                  1)   the four digits hhmm where hh is hour (00 to 23) and mm is minutes (00 to 59); or
                  2)   the six digits hhmmss where hh and mm are as in 1) above, and ss is seconds (00 to 59); and
             c)   either:
                  1)   the character Z; or
                  2)   one of the characters + or -, followed by hhmm, where hh is hour and mm is minutes.
  The alternatives in b) above allow varying precisions in the specification of the time.
  In alternative c) 1), the time is coordinated universal time. In alternative c) 2), the time (t1) specified by a) and b) above
  is the local time of day; the time differential (t2) specified by c) 2) above enables the coordinated universal time to be
  determined as follows:
             Coordinated universal time is t1 − t2
  EXAMPLE 1 – If local time of day is 7am on 2 January 1982 and coordinated universal time is 12 noon on 2 January
  1982, the value of UTCTime is either of:
             –    "8201021200Z"; or
             –    "8201020700-0500".

  EXAMPLE 2 – If local time of day is 7am on 2 January 2001 and coordinated universal time is 12 noon on 2 January
  2001, the value of UTCTime is either of:
             –    "0101021200Z"; or
             –    "0101020700-0500".

X.690 11.8.1:
  11.8.1    The encoding shall terminate with "Z", as described in the ITU-T X.680 | ISO/IEC 8824-1 clause on UTCTime.
-/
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

/- RFC text (verbatim):
X.680 46.3:
  46.3       The type is defined, using ASN.1, as follows:
             GeneralizedTime ::= [UNIVERSAL 24] IMPLICIT VisibleString

  with the values of the VisibleString restricted to strings of characters which are either:

           a)   a specification of a calendar date followed by a local time of day, consisting of:
                1)   a string representing the calendar date, as specified in ISO 8601, 4.1.2.2 – Basic format); followed
                     by:
                        NOTE 1 – This specifies a four-digit representation of the year, a two-digit representation of the month and
                        a two-digit representation of the day, without use of separators.
                2) a string representing the time of day to an accuracy of one hour, one minute, one second, or
                fractions of a second (to any degree of accuracy), using either comma or full stop as the decimal sign (as
                specified in ISO 8601, 4.2.2.2 and 4.2.2.3 – Basic format); optionally followed by:
                3)   a decimal fraction of a minute if seconds are omitted, or a decimal fraction of an hour if minutes and
                     seconds are omitted (as specified in ISO 8601, 4.2.2.4); or
                        NOTE 2 – ISO 8601 specifies the use of either a comma or a full stop as the decimal sign. There are no
                        other separators present. It is recommended that in any given ASN.1 specification, either comma or full stop
                        be consistently used as the decimal sign.
           b)   a specification of a calendar date and a UTC time consisting of the characters in a) above followed by an
                upper-case letter Z; or
           c)   a specification of a calendar date, the local time, and the exact difference between local time of day and
                UTC as specified in ISO 8601, with the minutes component optionally omitted if the difference is an
                integral number of hours.
                        NOTE 3 – Early work on ASN.1 canonical encoding rules assumed that there was no actual concept of
                        accuracy, so that an abstract value that might be represented with a seconds component of 3.000 was
                        regarded as the same abstract value as one that was represented with a seconds component of 3, and forbade
                        the use of trailing zeros in canonical encoding fractional parts, and forbade the omission of seconds or
                        minutes and seconds. It also supported only the use of UTC time, not local time of day or local time of day
                        with a time difference component. This has not been changed in later editions of the ASN.1 standards, for
                        backwards compatibility. The TIME type (introduced into ASN.1 in 2004) recognizes that abstract values
                        can have an associated accuracy, and that (e.g.) the representations of seconds as 3.000 and 3 produces
                        different abstract values, and that local time of day and UTC specifications represent different abstract
                        values. The canonical encoding rules for TIME encode the full range of its abstract values, so use of TIME
                        may be preferred in new specifications to the use of GeneralizedTime.
           In case c), the part of the string formed as in case a) represents the local time of day (t1), and the (signed) time
                difference (t2) enables UTC to be determined. If t2 is positive, local time of day is ahead of UTC. We can
                thus determine UTC as:
           UTC is t1 − t2
  EXAMPLES
           Case a)
           "19851106210627.3"
           Local time of day 6 minutes, 27.3 seconds after 9 pm on 6 November 1985.
           Case b)
           "19851106210627.3Z"
           Coordinated universal time as above.
           Case c)
           "19851106210627.3-0500"
          Local time of day as in example a), with a coordinated universal time of 6 minutes, 27.3 seconds after 2 am on

X.690 11.7.1:
  11.7.1    The encoding shall terminate with a "Z", as described in the Rec. ITU-T X.680 | ISO/IEC 8824-1 clause on
  GeneralizedTime.
-/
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

/- RFC text (verbatim):
X.690 8.2.1:
  8.2.1        The encoding of a boolean value shall be primitive. The contents octets shall consist of a single octet.

X.690 8.2.2:
  8.2.2        If the boolean value is:
               FALSE

  the octet shall be zero.
  If the boolean value is
               TRUE

  the octet shall have any non-zero value, as a sender's option.
  EXAMPLE
  If of type BOOLEAN, the value TRUE can be encoded as:

                                            Boolean                    Length                    Contents

                                              0116                       0116                       FF16

X.690 11.1:
  11.1        Boolean values
  If the encoding represents the boolean value TRUE, its single contents octet shall have all eight bits set to one. (Contrast with
  8.2.2.)

X.690 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.

X.690 8.3.2:
  8.3.2      If the contents octets of an integer value encoding consist of more than one octet, then the bits of the first octet and
  bit 8 of the second octet:
               a)    shall not all be ones; and
               b)    shall not all be zero.
                    NOTE – These rules ensure that an integer value is always encoded in the smallest possible number of octets.

X.690 8.4:
  8.4          Encoding of an enumerated value
  The encoding of an enumerated value shall be that of the integer value with which it is associated.
        NOTE – It is primitive.

X.690 8.6.2:
  8.6.2        The contents octets for the primitive encoding shall contain an initial octet followed by zero, one or more subsequent
  octets.

X.690 8.7.2:
  8.7.2     The primitive encoding contains zero, one or more contents octets equal in value to the octets in the data value, in
  the order they appear in the data value, and with the most significant bit of an octet of the data value aligned with the most
  significant bit of an octet of the contents octets.

X.690 8.8.2:
  8.8.2        The contents octets shall not contain any octets.
        NOTE – The length octet is zero.

  EXAMPLE
  If of type NULL, the NULL value can be encoded as:
               Null Length
               0516 0016

X.690 8.19.2:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.

X.690 8.23.2:
  8.23.2     Each data value shall be encoded independently of other data values of the same type.

X.690 8.25:
  8.25       Encoding for values of the useful types
  The following "useful types" shall be encoded as if they had been replaced by their definitions given in clauses 46-48 of Rec.
  ITU-T X.680 | ISO/IEC 8824-1:
             –      generalized time;
             –      universal time;
             –      object descriptor.

X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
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

/- States no RFC rule: names the clause invalid contents break; X.690 defines no error codes. -/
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

/- RFC text (verbatim):
X.680 51.5.4:
  51.5.4      The unit of measure depends on the parent type, as follows:
              Type                             Unit of measure
              bit string                       bit
              octet string                     octet
              character string                 character
              set-of                           component value
              sequence-of                      component value
       NOTE – The count of the number of characters specified in this subclause for determining the size of a character string value
       shall be clearly distinguished from a count of octets. The count of characters shall be interpreted according to the definition of the
       collection of characters used in the type, in particular, in relation to references to the standards, tables or registration numbers in a
       register which can appear in such a definition.
-/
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

/- RFC text (verbatim):
X.680 20:
  20         Notation for the enumerated type
  20.1       The enumerated type (see 3.8.30) shall be referenced by the notation "EnumeratedType":
                  EnumeratedType ::=
                     ENUMERATED "{" Enumerations "}"

                  Enumerations ::=
                     RootEnumeration
                  |  RootEnumeration "," "..." ExceptionSpec
                  |  RootEnumeration "," "..." ExceptionSpec "," AdditionalEnumeration

                   RootEnumeration ::= Enumeration
                   AdditionalEnumeration ::= Enumeration
                   Enumeration ::= EnumerationItem | EnumerationItem "," Enumeration
                   EnumerationItem ::= identifier | NamedNumber
       NOTE 1 – Each value of an "EnumeratedType" has an identifier which is associated with a distinct integer. However, the values
       themselves are not expected to have any integer semantics. Specifying the "NamedNumber" alternative of "EnumerationItem"
       provides control of the representation of the value in order to facilitate compatible extensions.
       NOTE 2 – The numeric values inside the "NamedNumber"s in the "RootEnumeration" are not necessarily ordered or contiguous,
       and the numeric values inside the "NamedNumber"s in the "AdditionalEnumeration" are ordered but not necessarily contiguous.

  20.2       For each "NamedNumber", the "identifier" and the "SignedNumber" shall be distinct from all other
  "identifier"s and "SignedNumber"s in the "Enumeration". Subclauses 19.2 and 19.4 also apply to each
  "NamedNumber".
  20.3     Each "EnumerationItem" (in an "EnumeratedType") which is an "identifier" is successively assigned a distinct
  non-negative integer. For the "RootEnumeration", the successive integers starting with 0, but excluding any which are
  employed in "EnumerationItem"s which are "NamedNumber"s, are assigned.
       NOTE – An integer value is associated with an "EnumerationItem" to assist in the definition of encoding rules. It is not otherwise
       used in the ASN.1 specification.

  20.4     The value of each new                   "EnumerationItem"       shall    be   greater    than    all   previously    defined
  "AdditionalEnumeration"s in the type.
  20.5      When a "NamedNumber" is used in defining an "EnumerationItem" in the "AdditionalEnumeration", the
  value associated with it shall be different from the value of all previously defined "EnumerationItem"s (in this type)
  regardless of whether the previously defined "EnumerationItem"s occur in the enumeration root or not. For example:
  A ::= ENUMERATED {a, b, ..., c(0)}        -- invalid, since both 'a' and 'c' equal 0
  B ::= ENUMERATED {a, b, ..., c, d(2)} -- invalid, since both 'c' and 'd' equal 2
  C ::= ENUMERATED {a, b(3), ..., c(1)} -- valid, 'c' = 1
  D ::= ENUMERATED {a, b, ..., c(2)}        -- valid, 'c' = 2

  20.6       The value associated with the first "EnumerationItem" in the "AdditionalEnumeration" alternative that is an
  "identifier" (not a "NamedNumber") shall be the smallest value for which an "EnumerationItem" is not defined in the
  "RootEnumeration" and all preceding "EnumerationItem"s in the "AdditionalEnumeration" (if any) are smaller. For
  example, the following are all valid:
  A ::= ENUMERATED {a, b, ..., c}           -- c = 2
  B ::= ENUMERATED {a, b, c(0), ..., d} -- d = 3
  C ::= ENUMERATED {a, b, ..., c(3), d} -- d = 4
  D ::= ENUMERATED {a, z(25), ..., d}   -- d = 1

  20.7        The enumerated type has a tag which is universal class, number 10.
  20.8   The value of an enumerated type shall be defined by the notation "EnumeratedValue", or when used as an
  "XMLValue", by the notation "XMLEnumeratedValue". These productions are:
                   EnumeratedValue ::= identifier
                   XMLEnumeratedValue ::=
                     EmptyElementEnumerated
                   | TextEnumerated
                   EmptyElementEnumerated ::= "<" & identifier "/>"
                   TextEnumerated ::= identifier
  20.9     If an "EmptyElementEnumerated" appears in an "XMLValueAssignment", then there shall be no occurrence
  of "TextEnumerated" in that "XMLValueAssignment".
  20.10      The "identifier" in "EnumeratedValue" and in the two alternatives of "XMLEnumeratedValue" shall be equal
  to that of an "identifier" in the "EnumeratedType" sequence with which the value is associated.
  20.11      Within an instance of value notation for an enumerated type, any occurrence of a name that is both an
  "identifier" from the "Enumeration" and a reference name shall be interpreted as the "identifier".
-/
/-- ENUMERATED values belong to the declared enumeration. This is part of
the base type (X.680 20), not an optional subtype constraint. -/
def Schema.ValueOk : Schema → Value → Prop
  | .enumerated values, .enumerated i => i ∈ values
  | .enumerated _, _ => False
  | _, _ => True

/- RFC text (verbatim):
X.690 11.2.2:
  11.2.2 Where Rec. ITU-T X.680 | ISO/IEC 8824-1, 22.7, applies, the bitstring shall have all trailing 0 bits removed before
  it is encoded.
       NOTE 1 – In the case where a size constraint has been applied, the abstract value delivered by a decoder to the application will be one
       of those satisfying the size constraint and differing from the transmitted value only in the number of trailing 0 bits.
       NOTE 2 – If a bitstring value has no 1 bits, then an encoder shall encode the value with a length of 1 and an initial octet set to 0.
-/
/-- A schema is a BIT STRING type with named bits. -/
def Schema.IsNamedBits : Schema → Prop
  | .bitString true _ => True
  | _ => False

/-! ## Tags of a schema -/

/- RFC text (verbatim):
X.680 8.6:
  8.6          The canonical order for tags is based on the outermost tag of each type and is defined as follows:
               a)   those elements or alternatives with universal class tags shall appear first, followed by those with
                    application class tags, followed by those with context-specific tags, followed by those with private class
                    tags;
               b)   within each class of tags, the elements or alternatives shall appear in ascending order of their tag
                    numbers.

                                       Table 1 – Universal class tag assignments
       UNIVERSAL 0                        Reserved for use by the encoding rules
       UNIVERSAL 1                        Boolean type
       UNIVERSAL 2                        Integer type
       UNIVERSAL 3                        Bitstring type
       UNIVERSAL 4                        Octetstring type
       UNIVERSAL 5                        Null type
       UNIVERSAL 6                        Object identifier type
       UNIVERSAL 7                        Object descriptor type
       UNIVERSAL 8                        External type and Instance-of type
       UNIVERSAL 9                        Real type
       UNIVERSAL 10                       Enumerated type
       UNIVERSAL 11                       Embedded-pdv type
       UNIVERSAL 12                       UTF8String type
       UNIVERSAL 13                       Relative object identifier type
       UNIVERSAL 14                       The time type
       UNIVERSAL 15                       Reserved for future editions of this Recommendation | International Standard
       UNIVERSAL 16                       Sequence and Sequence-of types
       UNIVERSAL 17                       Set and Set-of types
       UNIVERSAL 18-22, 25-30             Character string types
       UNIVERSAL 23-24                    UTCTime and GeneralizedTime
       UNIVERSAL 31-34                    DATE, TIME-OF-DAY, DATE-TIME and DURATION respectively
       UNIVERSAL 35                       OID internationalized resource identifier type
       UNIVERSAL 36                       Relative OID internationalized resource identifier type
       UNIVERSAL 37-...                   Reserved for addenda to this Recommendation | International Standard

X.690 8.1.2.6:
  8.1.2.6 Rec. ITU-T X.680 | ISO/IEC 8824-1 specifies that the tag of a type defined using the CHOICE keyword takes the
  value of the tag of the type from which the chosen data value is taken.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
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

/- States no RFC rule: two schemas share no outermost tag; used for the X.680 distinct-tag rules quoted on SeqTagsDistinct and PairwiseTagsDisjoint. -/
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

/- RFC text (verbatim):
X.680 8.4:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/
/-- Universal tags of the types this spec leaves out (X.680 8.4 Table 1):
ObjectDescriptor 7, EXTERNAL and INSTANCE OF 8, REAL 9, EMBEDDED PDV 11,
RELATIVE-OID 13, TIME 14, VideotexString 21, GraphicString 25,
GeneralString 27, CHARACTER STRING 29, DATE 31, TIME-OF-DAY 32, DATE-TIME 33,
DURATION 34, OID-IRI 35 and RELATIVE-OID-IRI 36. -/
def leftOutUniversal : List Nat :=
  [7, 8, 9, 11, 13, 14, 21, 25, 27, 29, 31, 32, 33, 34, 35, 36]

/- RFC text (verbatim):
X.680 8.4:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/
/-- X.680 8.4 Table 1: universal 0 is reserved for the encoding rules, 15 for
future editions, 37 and up for addenda. -/
def ReservedUniversal (n : Nat) : Prop := n = 0 ∨ n = 15 ∨ n ≥ 37

/- RFC text (verbatim):
X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.

X.690 10.3:
  10.3        Set components
  The encodings of the component values of a set value shall appear in an order determined by their tags as specified in 8.6 of
  Rec. ITU-T X.680 | ISO/IEC 8824-1.
       NOTE – Where a component of the set is an untagged choice type, the location of that component in the ordering will depend on the
       tag of the choice component being encoded.

X.680 27.3:
  27.3    The "ComponentType" types in a set type shall all have different tags (see 31.2). The tag of each new
  "ComponentType" added to the "ExtensionAdditions" shall be canonically greater (see 8.6) than those of the other
  components in the "ExtensionAdditions".
       NOTE – Where the "TagDefault" for the module in which this notation appears is AUTOMATIC TAGS, this is achieved
       regardless of the actual "ComponentType"s, as a result of the application of 25.8. (See also 52.7.)
-/
/-- Components of a universal SET of unknown type: in the order of X.690 11.6
(a SET OF) or in strictly ascending canonical tag order (a SET, X.690 10.3;
X.680 27.3 makes the tags distinct). -/
def SetOrderAnyType (cs : List Node) : Prop :=
  cs.Pairwise (fun a b => PaddedLe a.encode b.encode) ∨
  cs.Pairwise (fun a b => Tag.lt a.tag b.tag)

/- RFC text (verbatim):
X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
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

/- RFC text (verbatim):
X.690 11.5:
  11.5      Set and sequence components with default value
  The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
  default value.

X.680 22.7:
  22.7       When a "NamedBitList" is used in defining a bitstring type ASN.1 encoding rules are free to add (or remove)
  arbitrarily any trailing 0 bits to (or from) values that are being encoded or decoded. Application designers should

  therefore ensure that different semantics are not associated with such values which differ only in the number of trailing

X.690 8.12.3:
  8.12.3       The order of data values need not be preserved by the encoding and subsequent decoding.

X.680 3.8.2:
  3.8.2    abstract value: A value whose definition is based only on the type used to carry some semantics,
  independently of how it is represented in any encoding.
        NOTE – Examples of abstract values are the values of the integer type, the boolean type, a character string type, or of a type
        which is a sequence (or a choice) of an integer and a boolean.
-/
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

/- States no RFC rule: field-by-field SameValue. -/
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

/- States no RFC rule: item-by-item SameValue. -/
/-- Item lists that are the same item by item, in this order. -/
inductive SameItems : Schema → List Value → List Value → Prop where
  | nil {s : Schema} : SameItems s [] []
  | cons {s : Schema} {v w : Value} {vs ws : List Value} :
      SameValue s v w → SameItems s vs ws → SameItems s (v :: vs) (w :: ws)

end

/- RFC text (verbatim):
X.690 11.5:
  11.5      Set and sequence components with default value
  The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
  default value.
-/
/-- Field `j` of `vs` is not encoded: an absent OPTIONAL component, or a
DEFAULT component whose value is the default (X.690 11.5). -/
def NotEncodedAt (fs : List (Schema × Presence)) (vs : List (Option Value)) (j : Nat) : Prop :=
  vs[j]? = some none ∨ vs[j]? = none ∨
  ∃ s d v, fs[j]? = some (s, .default d) ∧ vs[j]? = some (some v) ∧ SameValue s v d

/- RFC text (verbatim):
X.690 11.5:
  11.5      Set and sequence components with default value
  The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
  default value.

X.690 8.9.3:
  8.9.3        The encoding of a data value may, but need not, be present for a type which was referenced with the keyword
  OPTIONAL or the keyword DEFAULT. If present, it shall appear in the encoding at the point corresponding to the appearance
  of the type in the ASN.1 definition.
  EXAMPLE
  If of type:
  SEQUENCE {name           IA5String,        ok   BOOLEAN}

  the value:
  {name     "Smith",        ok    TRUE}

  can be encoded as:
               Sequence       Length         Contents
               3016           0A16
                                             IA5String       Length        Contents
                                             1616            0516          "Smith"
                                             Boolean         Length        Contents
                                             0116            0116          FF16
-/
/-- The fields at index `i` and after are all left out of the encoding. -/
def AbsentFrom (fs : List (Schema × Presence)) (vs : List (Option Value)) (i : Nat) : Prop :=
  ∀ j, i ≤ j → NotEncodedAt fs vs j

mutual

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).

X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.

X.690 8.10.3:
  8.10.3 The order of the encodings of the data values shall be the same as the order of the data values in the sequence-of
  value to be encoded.

X.690 8.11.2:
  8.11.2 The contents octets shall consist of the complete encoding of a data value from each of the types listed in the ASN.1
  definition of the set type, in an order chosen by the sender, unless the type was referenced with the keyword OPTIONAL or the
  keyword DEFAULT.

X.690 8.12.2:
  8.12.2       The text of 8.10.2 applies.

X.690 8.13:
  8.13         Encoding of a choice value
  The encoding of a choice value shall be the same as the encoding of a value of the chosen type.
     NOTE 1 – The encoding may be primitive or constructed depending on the chosen type.
     NOTE 2 – The tag used in the identifier octets is the tag of the chosen type, as specified in the ASN.1 definition of the choice type.

X.690 8.14.2:
  8.14.2 The encoding of a tagged value shall be derived from the complete encoding of the corresponding data value of the
  type appearing in the "TaggedType" notation (called the base encoding) as specified in 8.14.3 and 8.14.4.

X.690 8.14.3:
  8.14.3 If implicit tagging (see Rec. ITU-T X.680 | ISO/IEC 8824-1, 31.2.7) was not used in the definition of the type, the
  encoding shall be constructed and the contents octets shall be the complete base encoding.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.

X.690 10.3:
  10.3        Set components
  The encodings of the component values of a set value shall appear in an order determined by their tags as specified in 8.6 of
  Rec. ITU-T X.680 | ISO/IEC 8824-1.
       NOTE – Where a component of the set is an untagged choice type, the location of that component in the ordering will depend on the
       tag of the choice component being encoded.

X.690 11.5:
  11.5      Set and sequence components with default value
  The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
  default value.

X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/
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

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.9.3:
  8.9.3        The encoding of a data value may, but need not, be present for a type which was referenced with the keyword
  OPTIONAL or the keyword DEFAULT. If present, it shall appear in the encoding at the point corresponding to the appearance
  of the type in the ASN.1 definition.
  EXAMPLE
  If of type:
  SEQUENCE {name           IA5String,        ok   BOOLEAN}

  the value:
  {name     "Smith",        ok    TRUE}

  can be encoded as:
               Sequence       Length         Contents
               3016           0A16
                                             IA5String       Length        Contents
                                             1616            0516          "Smith"
                                             Boolean         Length        Contents
                                             0116            0116          FF16

X.690 8.11.2:
  8.11.2 The contents octets shall consist of the complete encoding of a data value from each of the types listed in the ASN.1
  definition of the set type, in an order chosen by the sender, unless the type was referenced with the keyword OPTIONAL or the
  keyword DEFAULT.

X.690 8.11.3:
  8.11.3       The encoding of a data value may, but need not, be present for a type which was referenced with the keyword
  OPTIONAL or the keyword DEFAULT.
     NOTE – The order of data values in a set value is not significant, and places no constraints on the order during transfer.

X.690 11.5:
  11.5      Set and sequence components with default value
  The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
  default value.

X.680 25.1:
  25.1     The notation for defining a sequence type (see 3.8.67) shall be the "SequenceType":
                SequenceType ::=
                    SEQUENCE "{" "}"
                |   SEQUENCE "{" ExtensionAndException OptionalExtensionMarker "}"
                |   SEQUENCE "{" ComponentTypeLists "}"

                ExtensionAndException ::= "..." | "..." ExceptionSpec
                OptionalExtensionMarker ::= "," "..." | empty
                ComponentTypeLists ::=
                   RootComponentTypeList
                   |   RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       OptionalExtensionMarker
                |  RootComponentTypeList "," ExtensionAndException ExtensionAdditions
                       ExtensionEndMarker "," RootComponentTypeList
                   |   ExtensionAndException ExtensionAdditions ExtensionEndMarker ","
                       RootComponentTypeList
                |  ExtensionAndException ExtensionAdditions OptionalExtensionMarker
                RootComponentTypeList ::= ComponentTypeList
                ExtensionEndMarker ::= "," "..."
                ExtensionAdditions ::=
                    "," ExtensionAdditionList
                |   empty
                ExtensionAdditionList ::=
                    ExtensionAddition
                |   ExtensionAdditionList "," ExtensionAddition
                ExtensionAddition ::=
                    ComponentType
                |   ExtensionAdditionGroup
                ExtensionAdditionGroup ::= "[[" VersionNumber ComponentTypeList "]]"
                VersionNumber ::= empty | number ":"
                ComponentTypeList ::=
                   ComponentType
                |  ComponentTypeList "," ComponentType
                ComponentType ::=
                   NamedType
                |  NamedType OPTIONAL
                |  NamedType DEFAULT Value
                |  COMPONENTS OF Type
-/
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

/- RFC text (verbatim):
X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.

X.690 8.10.3:
  8.10.3 The order of the encodings of the data values shall be the same as the order of the data values in the sequence-of
  value to be encoded.
-/
/-- Items of a SEQUENCE OF or SET OF, each encoded. -/
inductive EncItems : Schema → List Value → List Node → Prop where
  | nil {s : Schema} : EncItems s [] []
  | cons {s : Schema} {v : Value} {n : Node} {vs : List Value} {ns : List Node} :
      Enc s v n → EncItems s vs ns → EncItems s (v :: vs) (n :: ns)

end

/-! ## Decoding -/

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).

X.690 7.4:
  7.4          No alternative encodings are permitted by the Canonical Encoding Rules or Distinguished Encoding Rules.
-/
/-- Receiver acceptance of exactly `b`: assigned types meet DER and unknown
extension additions meet `OpenValid`. -/
def Decodes (s : Schema) (b : Bytes) (v : Value) : Prop :=
  ∃ n, Enc s v n ∧ LengthsOk n ∧ n.encode = b

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.11.2:
  8.11.2 The contents octets shall consist of the complete encoding of a data value from each of the types listed in the ASN.1
  definition of the set type, in an order chosen by the sender, unless the type was referenced with the keyword OPTIONAL or the
  keyword DEFAULT.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
/-- Strict sender encoding, with every component's type assigned. X.690
8.9.2, 8.11.2 and 8.15 require the component and assigned-type encodings;
clauses 10 and 11 make them DER. Opaque receiver extensions cannot serve as
evidence for a sender's encoding. -/
def Encodes (s : Schema) (v : Value) (b : Bytes) : Prop :=
  Decodes s.closed b v

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).
-/
/-- Receiver acceptance of a prefix denoting `v`, followed by `rest`, with
the same unknown-extension envelope guarantee as `Decodes`. -/
def DecodesPrefix (s : Schema) (b : Bytes) (v : Value) (rest : Bytes) : Prop :=
  ∃ n, Enc s v n ∧ LengthsOk n ∧ b = n.encode ++ rest

/- RFC text (verbatim):
X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
/-- `b` starts with an unknown extension envelope `n`, followed by `rest`. -/
def OpenPrefix (b : Bytes) (n : Node) (rest : Bytes) : Prop :=
  OpenValid n ∧ LengthsOk n ∧ b = n.encode ++ rest

/- RFC text (verbatim):
X.690 7.4:
  7.4          No alternative encodings are permitted by the Canonical Encoding Rules or Distinguished Encoding Rules.
-/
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

/- RFC text (verbatim):
X.690 8.1.2:
  8.1.2     Identifier octets
  8.1.2.1   The identifier octets shall encode the ASN.1 tag (class and number) of the type of the data value.
  8.1.2.2 For tags with a number ranging from zero to 30 (inclusive), the identifier octets shall comprise a single octet encoded
  as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as specified in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall encode the number of the tag as a binary integer with bit 5 as the most significant bit.

                                                    Table 1 – Encoding of class of tag

                                                Class                      Bit 8            Bit 7

                                Universal                                   0                 0
                                Application                                 0                 1
                                Context-specific                            1                 0
                                Private                                     1                 1

  8.1.2.3 Figure 3 illustrates the form of an identifier octet for a type with a tag whose number is in the range zero
  to 30 (inclusive).

                                           Figure 3 – Identifier octet (low tag number)
  8.1.2.4 For tags with a number greater than or equal to 31, the identifier shall comprise a leading octet followed by one or
  more subsequent octets.
  8.1.2.4.1 The leading octet shall be encoded as follows:
            a)   bits 8 and 7 shall be encoded to represent the class of the tag as listed in Table 1;
            b)   bit 6 shall be a zero or a one according to the rules of 8.1.2.5;
            c)   bits 5 to 1 shall be encoded as 111112.
  8.1.2.4.2 The subsequent octets shall encode the number of the tag as follows:
            a)   bit 8 of each octet shall be set to one unless it is the last octet of the identifier octets;
            b)   bits 7 to 1 of the first subsequent octet, followed by bits 7 to 1 of the second subsequent octet, followed in turn
                 by bits 7 to 1 of each further octet, up to and including the last subsequent octet in the identifier octets shall be
                 the encoding of an unsigned binary integer equal to the tag number, with bit 7 of the first subsequent octet as
                 the most significant bit;
            c)   bits 7 to 1 of the first subsequent octet shall not all be zero.
  8.1.2.4.3 Figure 4 illustrates the form of the identifier octets for a type with a tag whose number is greater than 30.

                                          Figure 4 – Identifier octets (high tag number)
  8.1.2.5   Bit 6 shall be set to zero if the encoding is primitive, and shall be set to one if the encoding is constructed.
     NOTE – Subsequent subclauses specify whether the encoding is primitive or constructed for each type.

  8.1.2.6 Rec. ITU-T X.680 | ISO/IEC 8824-1 specifies that the tag of a type defined using the CHOICE keyword takes the
  value of the tag of the type from which the chosen data value is taken.
  8.1.2.7 Rec. ITU-T X.681 | ISO/IEC 8824-2, 14.2 and 14.4, specifies that the tag of a type defined using
  "ObjectClassFieldType" is indeterminate if it is a type field, a variable-type value field, or a variable-type value set field. This
  type is subsequently defined to be an ASN.1 type, and the complete encoding is then identical to that of a value of the assigned
  type (including the identifier octets).

X.690 8.1.3:
  8.1.3     Length octets
  8.1.3.1   Two forms of length octets are specified. These are:
            a)   the definite form (see 8.1.3.3); and
            b)   the indefinite form (see 8.1.3.6).
  8.1.3.2   A sender shall:

             a)   use the definite form (see 8.1.3.3) if the encoding is primitive;
             b)   use either the definite form (see 8.1.3.3) or the indefinite form (see 8.1.3.6), a sender's option, if the encoding
                  is constructed and all immediately available;
             c)   use the indefinite form (see 8.1.3.6) if the encoding is constructed and is not all immediately available.
  8.1.3.3 For the definite form, the length octets shall consist of one or more octets, and shall represent the number of octets
  in the contents octets using either the short form (see 8.1.3.4) or the long form (see 8.1.3.5) as a sender's option.
      NOTE – The short form can only be used if the number of octets in the contents octets is less than or equal to 127.

  8.1.3.4 In the short form, the length octets shall consist of a single octet in which bit 8 is zero and bits 7 to 1 encode the
  number of octets in the contents octets (which may be zero), as an unsigned binary integer with bit 7 as the most significant
  bit.

  EXAMPLE
             L = 38 can be encoded as 001001102
  8.1.3.5 In the long form, the length octets shall consist of an initial octet and one or more subsequent octets. The initial
  octet shall be encoded as follows:
             a)   bit 8 shall be one;
             b)   bits 7 to 1 shall encode the number of subsequent octets in the length octets, as an unsigned binary integer with
                  bit 7 as the most significant bit;
             c)   the value 111111112 shall not be used.
                      NOTE 1 – This restriction is introduced for possible future extension.

  Bits 8 to 1 of the first subsequent octet, followed by bits 8 to 1 of the second subsequent octet, followed in turn by bits 8 to 1
  of each further octet up to and including the last subsequent octet, shall be the encoding of an unsigned binary integer equal
  to the number of octets in the contents octets, with bit 8 of the first subsequent octet as the most significant bit.

  EXAMPLE
             L = 201 can be encoded as:
                                                         100000012
                                                         110010012
      NOTE 2 – In the long form, it is a sender's option whether to use more length octets than the minimum necessary.

X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]
-/
inductive Fails : Schema → Bytes → Error → Prop where
  /-- The header does not read (X.690 8.1.2, 8.1.3, 10.1). -/
  | header {s : Schema} {b : Bytes} {e : Error} : readTlv b = .error e → Fails s b e
  /-- The tag is not one the schema allows. -/
  | tag {s : Schema} {b c r : Bytes} {h : Header} :
      readTlv b = .ok (h, c, r) → ¬ HasTag s h.tag → Fails s b .unexpectedTag
  /-- The contents are wrong for the schema. -/
  | content {s : Schema} {b c r : Bytes} {h : Header} {e : Error} :
      readTlv b = .ok (h, c, r) → HasTag s h.tag → ContentFails s h c e → Fails s b e

/- RFC text (verbatim):
X.690 8.1.2.5:
  8.1.2.5   Bit 6 shall be set to zero if the encoding is primitive, and shall be set to one if the encoding is constructed.
     NOTE – Subsequent subclauses specify whether the encoding is primitive or constructed for each type.

X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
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

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.9.3:
  8.9.3        The encoding of a data value may, but need not, be present for a type which was referenced with the keyword
  OPTIONAL or the keyword DEFAULT. If present, it shall appear in the encoding at the point corresponding to the appearance
  of the type in the ASN.1 definition.
  EXAMPLE
  If of type:
  SEQUENCE {name           IA5String,        ok   BOOLEAN}

  the value:
  {name     "Smith",        ok    TRUE}

  can be encoded as:
               Sequence       Length         Contents
               3016           0A16
                                             IA5String       Length        Contents
                                             1616            0516          "Smith"
                                             Boolean         Length        Contents
                                             0116            0116          FF16
-/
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

/- RFC text (verbatim):
X.690 8.11:
  8.11         Encoding of a set value
  8.11.1       The encoding of a set value shall be constructed.
  8.11.2 The contents octets shall consist of the complete encoding of a data value from each of the types listed in the ASN.1
  definition of the set type, in an order chosen by the sender, unless the type was referenced with the keyword OPTIONAL or the
  keyword DEFAULT.
  8.11.3       The encoding of a data value may, but need not, be present for a type which was referenced with the keyword
  OPTIONAL or the keyword DEFAULT.
     NOTE – The order of data values in a set value is not significant, and places no constraints on the order during transfer.

X.690 10.3:
  10.3        Set components
  The encodings of the component values of a set value shall appear in an order determined by their tags as specified in 8.6 of
  Rec. ITU-T X.680 | ISO/IEC 8824-1.
       NOTE – Where a component of the set is an untagged choice type, the location of that component in the ordering will depend on the
       tag of the choice component being encoded.

X.690 11.5:
  11.5      Set and sequence components with default value
  The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
  default value.

X.680 27.3:
  27.3    The "ComponentType" types in a set type shall all have different tags (see 31.2). The tag of each new
  "ComponentType" added to the "ExtensionAdditions" shall be canonically greater (see 8.6) than those of the other
  components in the "ExtensionAdditions".
       NOTE – Where the "TagDefault" for the module in which this notation appears is AUTOMATIC TAGS, this is achieved
       regardless of the actual "ComponentType"s, as a result of the application of 25.8. (See also 52.7.)
-/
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

/- RFC text (verbatim):
X.690 8.11.2:
  8.11.2 The contents octets shall consist of the complete encoding of a data value from each of the types listed in the ASN.1
  definition of the set type, in an order chosen by the sender, unless the type was referenced with the keyword OPTIONAL or the
  keyword DEFAULT.

X.690 8.11.3:
  8.11.3       The encoding of a data value may, but need not, be present for a type which was referenced with the keyword
  OPTIONAL or the keyword DEFAULT.
     NOTE – The order of data values in a set value is not significant, and places no constraints on the order during transfer.
-/
/-- Splitting `c` into consecutive TLVs hits a header error. Empty contents
finish a component list successfully (X.690 8.11.2 and 8.11.3). -/
inductive SplitFails : Bytes → Error → Prop where
  | here {c : Bytes} {e : Error} : c ≠ [] → readTlv c = .error e → SplitFails c e
  | next {c c' r : Bytes} {h : Header} {e : Error} :
      readTlv c = .ok (h, c', r) → SplitFails r e → SplitFails c e

/- RFC text (verbatim):
X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.

X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/
/-- Reading the items of a SEQUENCE OF or SET OF from `c`. -/
inductive ItemsFail : Schema → Bytes → Error → Prop where
  | here {s : Schema} {c : Bytes} {e : Error} : c ≠ [] → Fails s c e → ItemsFail s c e
  | next {s : Schema} {c r : Bytes} {v : Value} {e : Error} :
      DecodesPrefix s c v r → ItemsFail s r e → ItemsFail s c e

/- RFC text (verbatim):
X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
/-- One open type encoding at the start of `b` is invalid. -/
inductive OpenFails : Bytes → Error → Prop where
  | header {b : Bytes} {e : Error} : readTlv b = .error e → OpenFails b e
  | content {b c r : Bytes} {h : Header} {e : Error} :
      readTlv b = .ok (h, c, r) → OpenContentFails h c e → OpenFails b e

/- RFC text (verbatim):
X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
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

/- RFC text (verbatim):
X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
/-- A list of consecutive open type encodings in `c` has an invalid one. -/
inductive OpenListFails : Bytes → Error → Prop where
  | here {c : Bytes} {e : Error} : c ≠ [] → OpenFails c e → OpenListFails c e
  | next {c r : Bytes} {n : Node} {e : Error} :
      OpenPrefix c n r → OpenListFails r e → OpenListFails c e

/- RFC text (verbatim):
X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
/-- `c` is exactly the valid open type encodings `ns`, one after another. -/
inductive OpenListDecodes : Bytes → List Node → Prop where
  | nil : OpenListDecodes [] []
  | cons {c r : Bytes} {n : Node} {ns : List Node} :
      OpenPrefix c n r → OpenListDecodes r ns → OpenListDecodes c (n :: ns)

/- RFC text (verbatim):
X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.
-/
/-- `c` is exactly the encodings of `items` of schema `s`, one after another. -/
inductive ItemsDecode : Schema → Bytes → List Value → Prop where
  | nil {s : Schema} : ItemsDecode s [] []
  | cons {s : Schema} {c r : Bytes} {v : Value} {vs : List Value} :
      DecodesPrefix s c v r → ItemsDecode s r vs → ItemsDecode s c (v :: vs)

end

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).
-/
/-- A whole message `b` of schema `s` is rejected with error `e`: its single
value fails, or a valid value is followed by more octets. -/
def MessageFails (s : Schema) (b : Bytes) (e : Error) : Prop :=
  Fails s b e ∨ (e = .trailingData ∧ ∃ v r, DecodesPrefix s b v r ∧ r ≠ [])

/-! ## Well-formed schemas (X.680)

The rules ASN.1 places on type definitions so that every encoding has one
reading. A decoder is judged only on well-formed schemas. -/

/- RFC text (verbatim):
X.680 25.6.1:
  25.6.1  Where there are one or more consecutive occurrences of "ComponentType" that are all marked OPTIONAL or
  DEFAULT, the tags of those "ComponentType"s and of any immediately following component type in the series shall be
  distinct (see 31.2). If automatic tagging was selected, the requirement that tags be distinct applies only after automatic
  tagging has been performed, and will always be satisfied.
-/
/-- X.680 25.6.1: in a run of consecutive OPTIONAL or DEFAULT components,
those components and the component right after the run have distinct tags. -/
def SeqTagsDistinct (fs : List (Schema × Presence)) : Prop :=
  ∀ (i j : Nat) (a b : Schema × Presence), i < j → fs[i]? = some a → fs[j]? = some b →
    (∀ (k : Nat) (f : Schema × Presence), i ≤ k → k < j → fs[k]? = some f →
      ∀ q, f.2 = q → q ≠ Presence.required) →
    TagsDisjoint a.1 b.1

/- RFC text (verbatim):
X.680 27.3:
  27.3    The "ComponentType" types in a set type shall all have different tags (see 31.2). The tag of each new
  "ComponentType" added to the "ExtensionAdditions" shall be canonically greater (see 8.6) than those of the other
  components in the "ExtensionAdditions".
       NOTE – Where the "TagDefault" for the module in which this notation appears is AUTOMATIC TAGS, this is achieved
       regardless of the actual "ComponentType"s, as a result of the application of 25.8. (See also 52.7.)

X.680 29.3:
  29.3      The types defined in the "AlternativeTypeList" productions in an "AlternativeTypeLists" shall have distinct
  tags (see 31.2, and 52.7). If automatic tagging was selected, the requirement that tags be distinct applies only after
  automatic tagging has been performed, and will always be satisfied.
-/
/-- Components of a SET or alternatives of a CHOICE have distinct tags
(X.680 27.3, 29.3). -/
def PairwiseTagsDisjoint (ss : List Schema) : Prop :=
  ∀ (i j : Nat) (a b : Schema), i ≠ j → ss[i]? = some a → ss[j]? = some b → TagsDisjoint a b

/- RFC text (verbatim):
X.680 52.7.3:
  52.7.3 The conceptually-added element is defined to have a tag which is distinct from the tag of all normal ASN.1
  types, but which matches the tag of all such conceptually-added elements and matches the indeterminate tag of the
  open type, as specified in Rec. ITU-T X.681 | ISO/IEC 8824-2, 14.2, Note 2.
      NOTE – The rules concerning tag uniqueness relating to the conceptually added element and to the open type, together with the
      rules requiring distinct tags (see 25.6 to 25.7, 27.3 and 29.3) are necessary and sufficient to ensure that:
          a)    any unknown extension addition can be unambiguously attributed to a single insertion point when a BER encoding is
                decoded; and
          b)    unknown extension additions can never be confused with OPTIONAL elements.
      In PER the above rules are sufficient but are not necessary to ensure these properties. They are nonetheless imposed as rules
      of ASN.1 to ensure independence of the notation from encoding rules.
-/
/-- X.680 52.7.3: only an open type, directly or in an untagged CHOICE,
matches the conceptual tag at an extension insertion point. -/
inductive HasExtensionTag : Schema → Prop where
  | openType {s : Schema} : HasExtensionTag (.openType s)
  | choice {alts : List Schema} {a : Schema} :
      a ∈ alts → HasExtensionTag a → HasExtensionTag (.choice alts)

/- RFC text (verbatim):
X.680 25.6.1:
  25.6.1  Where there are one or more consecutive occurrences of "ComponentType" that are all marked OPTIONAL or
  DEFAULT, the tags of those "ComponentType"s and of any immediately following component type in the series shall be
  distinct (see 31.2). If automatic tagging was selected, the requirement that tags be distinct applies only after automatic
  tagging has been performed, and will always be satisfied.

X.680 52.7.1:
  52.7.1 A new element or alternative (called the conceptually-added element, see 52.7.2) is conceptually added at the
  extension insertion point if:
             a)    there are no extension markers but extensibility is implied in the module header, and then an extension
                   marker is added and the new element is added as the first addition after that extension marker; or

             b)   there is a single extension marker in a CHOICE or SEQUENCE or SET, and then the new element is added
                  at the end of the CHOICE or SEQUENCE or SET immediately prior to the closing brace; or
             c)   there are two extension markers in a CHOICE or SEQUENCE or SET, and then the new element is added
                  immediately before the second extension marker.
-/
/-- X.680 25.6.1 and 52.7.1 to 52.7.4: the trailing OPTIONAL or DEFAULT
components must have tags distinct from the conceptual extension element. -/
def SeqExtensionTagsDistinct (fs : List (Schema × Presence)) : Prop :=
  ∀ (i : Nat) (f : Schema × Presence), fs[i]? = some f →
    (∀ (j : Nat) (g : Schema × Presence), i ≤ j → fs[j]? = some g →
      g.2 ≠ Presence.required) → ¬ HasExtensionTag f.1

/- States no RFC rule: a schema that is an untagged CHOICE or open type; the X.680 31.2.9 rule is quoted on WellFormed. -/
/-- A schema is an untagged CHOICE or an untagged open type. -/
def Schema.IsChoiceOrOpen : Schema → Prop
  | .choice _ => True
  | .openType _ => True
  | _ => False

/- RFC text (verbatim):
X.680 49.7:
  49.7       The notation "SubtypeConstraint" is the general-purpose "ElementSetSpecs" notation (see clause 50):
                   SubtypeConstraint ::= ElementSetSpecs
  In this context, the elements are values of the parent type (the governor of the element set is the parent type). There shall
  be at least one element in the set.

X.680 51.5.3:
  51.5.3 The "Constraint" specifies the permitted integer values for the length of the specified values, and takes the
  form of any constraint which can be applied to the following parent type:
              INTEGER (0 .. MAX)

  The "Constraint" shall use the "SubtypeConstraint" alternative of "ConstraintSpec".
-/
/-- A SIZE subtype has at least one value (X.680 49.7, 51.5.3). -/
def SizeRange.Nonempty (sz : SizeRange) : Prop := sz.Contains sz.min

/- RFC text (verbatim):
X.680 20.1:
  20.1       The enumerated type (see 3.8.30) shall be referenced by the notation "EnumeratedType":
                  EnumeratedType ::=
                     ENUMERATED "{" Enumerations "}"

                  Enumerations ::=
                     RootEnumeration
                  |  RootEnumeration "," "..." ExceptionSpec
                  |  RootEnumeration "," "..." ExceptionSpec "," AdditionalEnumeration

                   RootEnumeration ::= Enumeration
                   AdditionalEnumeration ::= Enumeration
                   Enumeration ::= EnumerationItem | EnumerationItem "," Enumeration
                   EnumerationItem ::= identifier | NamedNumber
       NOTE 1 – Each value of an "EnumeratedType" has an identifier which is associated with a distinct integer. However, the values
       themselves are not expected to have any integer semantics. Specifying the "NamedNumber" alternative of "EnumerationItem"
       provides control of the representation of the value in order to facilitate compatible extensions.
       NOTE 2 – The numeric values inside the "NamedNumber"s in the "RootEnumeration" are not necessarily ordered or contiguous,
       and the numeric values inside the "NamedNumber"s in the "AdditionalEnumeration" are ordered but not necessarily contiguous.

X.680 20.2:
  20.2       For each "NamedNumber", the "identifier" and the "SignedNumber" shall be distinct from all other
  "identifier"s and "SignedNumber"s in the "Enumeration". Subclauses 19.2 and 19.4 also apply to each
  "NamedNumber".

X.680 49.7:
  49.7       The notation "SubtypeConstraint" is the general-purpose "ElementSetSpecs" notation (see clause 50):
                   SubtypeConstraint ::= ElementSetSpecs
  In this context, the elements are values of the parent type (the governor of the element set is the parent type). There shall
  be at least one element in the set.
-/
/-- Primitive type declarations have nonempty SIZE ranges and nonempty,
distinct ENUMERATED associated integers (X.680 20.1, 20.2, 49.7). -/
def Schema.PrimTypeOk : Schema → Prop
  | .enumerated values => values ≠ [] ∧ values.Nodup
  | .bitString _ sz | .octetString sz | .string _ sz => sz.Nonempty
  | _ => True

/- RFC text (verbatim):
X.680 25.6.1:
  25.6.1  Where there are one or more consecutive occurrences of "ComponentType" that are all marked OPTIONAL or
  DEFAULT, the tags of those "ComponentType"s and of any immediately following component type in the series shall be
  distinct (see 31.2). If automatic tagging was selected, the requirement that tags be distinct applies only after automatic
  tagging has been performed, and will always be satisfied.

X.680 27.3:
  27.3    The "ComponentType" types in a set type shall all have different tags (see 31.2). The tag of each new
  "ComponentType" added to the "ExtensionAdditions" shall be canonically greater (see 8.6) than those of the other
  components in the "ExtensionAdditions".
       NOTE – Where the "TagDefault" for the module in which this notation appears is AUTOMATIC TAGS, this is achieved
       regardless of the actual "ComponentType"s, as a result of the application of 25.8. (See also 52.7.)

X.680 29.3:
  29.3      The types defined in the "AlternativeTypeList" productions in an "AlternativeTypeLists" shall have distinct
  tags (see 31.2, and 52.7). If automatic tagging was selected, the requirement that tags be distinct applies only after
  automatic tagging has been performed, and will always be satisfied.

X.680 31.2.9:
  31.2.9 The IMPLICIT alternative shall not be used if the type defined by "Type" is an untagged choice type or an
  untagged open type or an untagged "DummyReference" (see Rec. ITU-T X.683 | ISO/IEC 8824-4, 8.3).

X.680 52.7.3:
  52.7.3 The conceptually-added element is defined to have a tag which is distinct from the tag of all normal ASN.1
  types, but which matches the tag of all such conceptually-added elements and matches the indeterminate tag of the
  open type, as specified in Rec. ITU-T X.681 | ISO/IEC 8824-2, 14.2, Note 2.
      NOTE – The rules concerning tag uniqueness relating to the conceptually added element and to the open type, together with the
      rules requiring distinct tags (see 25.6 to 25.7, 27.3 and 29.3) are necessary and sufficient to ensure that:
          a)    any unknown extension addition can be unambiguously attributed to a single insertion point when a BER encoding is
                decoded; and
          b)    unknown extension additions can never be confused with OPTIONAL elements.
      In PER the above rules are sufficient but are not necessary to ensure these properties. They are nonetheless imposed as rules
      of ASN.1 to ensure independence of the notation from encoding rules.
-/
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

/- RFC text (verbatim):
X.690 7.4:
  7.4          No alternative encodings are permitted by the Canonical Encoding Rules or Distinguished Encoding Rules.

X.690 7.3:
  7.3     Alternative encodings are permitted by the basic encoding rules as a sender's option. Receivers who claim
  conformance to the basic encoding rules shall support all alternatives.
        NOTE – Examples of such alternative encodings appear in 8.1.3.2 b) and Table 3.
-/
/-- A decoder meets receiver acceptance for every well-formed schema and
input: results satisfy `Decodes`, all accepted inputs produce a value, and
errors identify broken rules. Unknown additions carry the `OpenValid`
envelope guarantee, not a claim about their actual hidden types. -/
def DecoderCorrect (dec : Schema → Bytes → Except Error Value) : Prop :=
  ∀ s, WellFormed s → ∀ b,
    (∀ v, dec s b = .ok v → Decodes s b v) ∧
    ((∃ v, Decodes s b v) → ∃ v, dec s b = .ok v) ∧
    (∀ e, dec s b = .error e → MessageFails s b e)

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.11.2:
  8.11.2 The contents octets shall consist of the complete encoding of a data value from each of the types listed in the ASN.1
  definition of the set type, in an order chosen by the sender, unless the type was referenced with the keyword OPTIONAL or the
  keyword DEFAULT.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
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
