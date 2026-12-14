import Asn1.Spec.ProtoSpec.Tail1

section

namespace Asn1Spec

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


end Asn1Spec

end
