import Asn1.Spec.ProtoSpec

section

namespace Asn1Spec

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


end Asn1Spec

end
