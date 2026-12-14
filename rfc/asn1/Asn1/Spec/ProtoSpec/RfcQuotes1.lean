/-! Verbatim standards quotes and overview extracted from `Asn1/Spec/ProtoSpec.lean` (part 1 of 3). -/

/-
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

/- States no RFC rule: octet strings. -/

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

/- RFC text (verbatim):
X.680 8.4:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/

/- RFC text (verbatim):
X.680 8.1:
  8.1       A tag is specified (either within the text of this Recommendation | International Standard or by using a type
  prefix) by giving a class and a number within the class. The class is one of:
               –    universal;
               –    application;
               –    private;
               –    context-specific.
-/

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

/- States no RFC rule: base-128 digits of a number; X.690 8.1.2.4.2 and 8.19.2 are quoted where they are used. -/

/- States no RFC rule: base-256 digits of a number; X.690 8.1.3.5 and 10.1 are quoted where they are used. -/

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

/- States no RFC rule: the unsigned big-endian value of octets. -/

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

/- RFC text (verbatim):
X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]
-/

/- States no RFC rule: X.690 defines no error codes; each constructor names the clause an input breaks. -/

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

/- RFC text (verbatim):
X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]
-/

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).
-/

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

/- States no RFC rule: the tag of the first TLV of some octets. -/

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.
-/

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

/- States no RFC rule: the tag of an encoding tree node. -/

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).
-/

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.
-/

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

/- RFC text (verbatim):
X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/

/- RFC text (verbatim):
X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/

/- RFC text (verbatim):
X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/

/- RFC text (verbatim):
X.680 8.4:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.
-/

