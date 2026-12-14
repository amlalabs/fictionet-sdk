import Asn1.Spec.ProtoSpec
import Asn1.Spec.ProtoSpec.Tail2

section

set_option autoImplicit false

/-!
# BER, and the universal types read without a schema

`Asn1ProtoSpec` states the distinguished encoding rules over the encoding
tree `Node`. This file adds, over the same `Node`, `Tag` and content rules:

* the basic encoding rules of X.690 clause 8 (`BerLength`, `BerNode`,
  `BerSeq`), so that `NodeEncodes .ber` and `NodeEncodes .der` read the same
  trees;
* the BER relaxations of the content rules (constructed OCTET STRING and BIT
  STRING segments, non-zero BIT STRING padding, the time forms with offsets,
  missing seconds and fractions);
* the universal types X.690 encodes that `Asn1ProtoSpec` does not schema:
  REAL (8.5, 11.3), RELATIVE-OID (8.20), EXTERNAL (8.18), EMBEDDED PDV and
  CHARACTER STRING (8.17, 8.24), and the register-defined strings;
* `Node.intrinsic`: the rules of a universal tag inside a value read without
  its type (an open type, an unknown parameter or attribute).

Every DER rule here is the one `Asn1ProtoSpec` states: `NodeEncodes .der` is
`LengthsOk` with `Node.encode`; INTEGER contents are `IntegerContentOk` and
`twosComplement`; OBJECT IDENTIFIER contents are `OidContent`; BIT STRING
contents under DER are `BitStringContent`; the set-of order is `PaddedLe`;
the restricted strings are `StringContent` and `TeletexContent`; the DER
times are `UtcTimeContent` and `GenTimeContent`.

The private key specification (`rfc/keys`) reads its structures with these
definitions and states no X.690 rule of its own.
-/

namespace Asn1Spec

/-! ## The encoding tree -/

/- States no RFC rule: the tag number of a node. -/
def Node.num (t : Node) : Nat := t.tag.number

/- States no RFC rule: the tag class of a node. -/
def Node.cls (t : Node) : TagClass := t.tag.cls

/- States no RFC rule: a node carries the given tag. -/
def Node.HasTag (t : Node) (c : TagClass) (n : Nat) : Prop := t.tag = ⟨c, n⟩

/- States no RFC rule: a primitive node from a class and a number. -/
/-- A primitive node with the tag of class `c` and number `n`. -/
abbrev Node.primT (c : TagClass) (n : Nat) (contents : Bytes) : Node := .prim ⟨c, n⟩ contents

/- States no RFC rule: a constructed node from a class and a number. -/
/-- A constructed node with the tag of class `c` and number `n`. -/
abbrev Node.consT (c : TagClass) (n : Nat) (children : List Node) : Node := .cons ⟨c, n⟩ children

mutual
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

X.690 8.1.5:
  8.1.5      End-of-contents octets
  The end-of-contents octets shall be present if the length is encoded as specified in 8.1.3.6, otherwise they shall not be present.
  The end-of-contents octets shall consist of two zero octets.
      NOTE – The end-of-contents octets can be considered as the encoding of a value whose tag is universal class, whose form is primitive,
      whose number of the tag is zero, and whose contents are absent, thus:

                                           End-of-contents                    Length             Contents

                                                 0016                          0016               Absent
-/
/-- X.680 8.6: UNIVERSAL 0 is reserved for the encoding rules (BER's
end-of-contents, X.690 8.1.5); no data value carries it. -/
def Node.wf : Node → Prop
  | .prim t _ => t ≠ Tag.univ 0
  | .cons t ch => t ≠ Tag.univ 0 ∧ Node.wfList ch

/- States no RFC rule: Node.wf over a list. -/
def Node.wfList : List Node → Prop
  | [] => True
  | t :: ts => t.wf ∧ Node.wfList ts
end

/-! ## Basic encoding rules -/

/- RFC text (verbatim):
X.690 8.1.3.2:
  8.1.3.2   A sender shall:

             a)   use the definite form (see 8.1.3.3) if the encoding is primitive;
             b)   use either the definite form (see 8.1.3.3) or the indefinite form (see 8.1.3.6), a sender's option, if the encoding
                  is constructed and all immediately available;
             c)   use the indefinite form (see 8.1.3.6) if the encoding is constructed and is not all immediately available.

X.690 8.1.3.4:
  8.1.3.4 In the short form, the length octets shall consist of a single octet in which bit 8 is zero and bits 7 to 1 encode the
  number of octets in the contents octets (which may be zero), as an unsigned binary integer with bit 7 as the most significant
  bit.

  EXAMPLE
             L = 38 can be encoded as 001001102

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
/-- BER lengths, X.690 8.1.3: the short form for 0 to 127 (8.1.3.4) or the
long form with 1 to 126 subsequent octets, leading zero octets allowed, used
for any length at the sender's option (8.1.3.2 b, 8.1.3.5). The indefinite
form is in `BerNode`. -/
inductive BerLength : Nat → Bytes → Prop
  | short {n : Nat} : n < 128 → BerLength n [UInt8.ofNat n]
  | long {bs : Bytes} : 1 ≤ bs.length → bs.length ≤ 126 →
      BerLength (bigEndian bs) (UInt8.ofNat (128 + bs.length) :: bs)

mutual
/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).

X.690 8.1.3.6:
  8.1.3.6 For the indefinite form, the length octets indicate that the contents octets are terminated by end-of-contents octets
  (see 8.1.5), and shall consist of a single octet.

X.690 8.1.5:
  8.1.5      End-of-contents octets
  The end-of-contents octets shall be present if the length is encoded as specified in 8.1.3.6, otherwise they shall not be present.
  The end-of-contents octets shall consist of two zero octets.
      NOTE – The end-of-contents octets can be considered as the encoding of a value whose tag is universal class, whose form is primitive,
      whose number of the tag is zero, and whose contents are absent, thus:

                                           End-of-contents                    Length             Contents

                                                 0016                          0016               Absent
-/
/-- BER encodings of a tree (X.690 clause 8). Primitive encodings use the
definite form (8.1.3.2 a). Constructed encodings use the definite form or the
indefinite form: `0x80`, the nested encodings, then the end-of-contents octets
`00 00` (8.1.3.6, 8.1.5). -/
inductive BerNode : Node → Bytes → Prop
  | prim {t : Tag} {b l : Bytes} :
      BerLength b.length l → BerNode (.prim t b) (identifierOctets t false ++ l ++ b)
  | consDefinite {t : Tag} {ch : List Node} {body l : Bytes} :
      BerSeq ch body → BerLength body.length l →
      BerNode (.cons t ch) (identifierOctets t true ++ l ++ body)
  | consIndefinite {t : Tag} {ch : List Node} {body : Bytes} :
      BerSeq ch body →
      BerNode (.cons t ch) (identifierOctets t true ++ [0x80] ++ body ++ [0, 0])

/- RFC text (verbatim):
X.690 8.9.2:
  8.9.2    The contents octets shall consist of the complete encoding of one data value from each of the types listed in the
  ASN.1 definition of the sequence type, in the order of their appearance in the definition, unless the type was referenced with
  the keyword OPTIONAL or the keyword DEFAULT.

X.690 8.10.2:
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.
-/
inductive BerSeq : List Node → Bytes → Prop
  | nil : BerSeq [] []
  | cons {t : Node} {ts : List Node} {a b : Bytes} :
      BerNode t a → BerSeq ts b → BerSeq (t :: ts) (a ++ b)
end

/- RFC text (verbatim):
X.690 7.3:
  7.3     Alternative encodings are permitted by the basic encoding rules as a sender's option. Receivers who claim
  conformance to the basic encoding rules shall support all alternatives.
        NOTE – Examples of such alternative encodings appear in 8.1.3.2 b) and Table 3.

X.690 7.4:
  7.4          No alternative encodings are permitted by the Canonical Encoding Rules or Distinguished Encoding Rules.
-/
/-- The encoding rules a party uses. -/
inductive Rules
  | der
  | ber
  deriving DecidableEq, Repr

/- RFC text (verbatim):
X.690 8.1.1.1:
  8.1.1.1      The encoding of a data value shall consist of four components which shall appear in the following order:
               a)   identifier octets (see 8.1.2);
               b)   length octets (see 8.1.3);
               c)   contents octets (see 8.1.4);
               d)   end-of-contents octets (see 8.1.5).

X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]

X.690 7.3:
  7.3     Alternative encodings are permitted by the basic encoding rules as a sender's option. Receivers who claim
  conformance to the basic encoding rules shall support all alternatives.
        NOTE – Examples of such alternative encodings appear in 8.1.3.2 b) and Table 3.

X.690 7.4:
  7.4          No alternative encodings are permitted by the Canonical Encoding Rules or Distinguished Encoding Rules.
-/
/-- `NodeEncodes r t b`: the octets `b` are exactly one encoding of the tree
`t` under rules `r`, with nothing before or after it. DER is the encoding
`Asn1ProtoSpec` states (`Node.encode`, minimal definite lengths). -/
def NodeEncodes : Rules → Node → Bytes → Prop
  | .der, t, b => t.wf ∧ LengthsOk t ∧ t.encode = b
  | .ber, t, b => t.wf ∧ BerNode t b

/-! ## Contents of the universal types -/

/- RFC text (verbatim):
X.690 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.

X.690 8.3.2:
  8.3.2      If the contents octets of an integer value encoding consist of more than one octet, then the bits of the first octet and
  bit 8 of the second octet:
               a)    shall not all be ones; and
               b)    shall not all be zero.
                    NOTE – These rules ensure that an integer value is always encoded in the smallest possible number of octets.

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
/-- An INTEGER (X.690 8.3) under the tag of class `c` and number `n`;
INTEGER is always primitive (8.3.1). The rules are the same in BER and DER. -/
def IntNode (c : TagClass) (n : Nat) (t : Node) (i : Int) : Prop :=
  ∃ b, t = .prim ⟨c, n⟩ b ∧ IntegerContentOk b ∧ twosComplement b = i

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.

X.690 8.3.1:
  8.3.1        The encoding of an integer value shall be primitive. The contents octets shall consist of one or more octets.
-/
/-- A universal INTEGER (tag 2). -/
def UIntNode (t : Node) (i : Int) : Prop := IntNode .universal 2 t i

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
/-- An OBJECT IDENTIFIER value: its arcs. -/
structure Oid where
  arcs : List Nat
  deriving DecidableEq, Repr, Inhabited

/- RFC text (verbatim):
X.690 8.19.4:
  8.19.4 The numerical value of the first subidentifier is derived from the values of the first two object identifier components
  in the object identifier value being encoded, using the formula:

                                                                 (X*40) + Y
  where X is the value of the first object identifier component and Y is the value of the second object identifier component.
       NOTE – This packing of the first two object identifier components recognizes that only three values are allocated from the root node,
       and at most 39 subsequent values from nodes reached by X = 0 and X = 1.
-/
/-- X.690 8.19.4: the first subidentifier is `(X*40) + Y`, so the first arc is
0, 1 or 2 and the second at most 39 under arcs 0 and 1. -/
def Oid.valid (o : Oid) : Prop :=
  match o.arcs with
  | x :: y :: _ => x ≤ 2 ∧ (x < 2 → y ≤ 39)
  | _ => False

/- RFC text (verbatim):
X.690 8.19.1:
  8.19.1      The encoding of an object identifier value shall be primitive.

X.690 8.19.2:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.
-/
/-- An OBJECT IDENTIFIER (universal 6, primitive: X.690 8.19.1) with contents
`OidContent` (8.19.2 to 8.19.4). The rules are the same in BER and DER. -/
def OidNode (t : Node) (o : Oid) : Prop :=
  o.valid ∧ ∃ c, t = .prim (Tag.univ 6) c ∧ OidContent c o.arcs

/- RFC text (verbatim):
X.690 8.19.2:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.

X.690 8.19.4:
  8.19.4 The numerical value of the first subidentifier is derived from the values of the first two object identifier components
  in the object identifier value being encoded, using the formula:

                                                                 (X*40) + Y
  where X is the value of the first object identifier component and Y is the value of the second object identifier component.
       NOTE – This packing of the first two object identifier components recognizes that only three values are allocated from the root node,
       and at most 39 subsequent values from nodes reached by X = 0 and X = 1.
-/
/-- The contents octets a sender writes for a valid OBJECT IDENTIFIER: the
first subidentifier `40 * X + Y`, then the others, each in base 128 with the
fewest octets and bit 8 set on all but the last (X.690 8.19.2 to 8.19.4).
These are the contents `OidContent` reads back as the same arcs. -/
def Oid.content (o : Oid) : Bytes :=
  match o.arcs with
  | x :: y :: rest =>
    markContinuation (base128 (40 * x + y)) ++ rest.flatMap (fun a => markContinuation (base128 a))
  | _ => []

/- RFC text (verbatim):
X.690 8.8.1:
  8.8.1        The encoding of a null value shall be primitive.

X.690 8.8.2:
  8.8.2        The contents octets shall not contain any octets.
        NOTE – The length octet is zero.

  EXAMPLE
  If of type NULL, the NULL value can be encoded as:
               Null Length
               0516 0016
-/
/-- A NULL (universal 5, primitive, no contents octets: X.690 8.8). -/
def NullNode (t : Node) : Prop := t = .prim (Tag.univ 5) []

mutual
/- RFC text (verbatim):
X.690 8.7.1:
  8.7.1        The encoding of an octetstring value shall be either primitive or constructed at the option of the sender.
        NOTE – Where it is necessary to transfer part of an octet string before the entire octetstring is available, the constructed encoding is
        used.

X.690 8.7.2:
  8.7.2     The primitive encoding contains zero, one or more contents octets equal in value to the octets in the data value, in
  the order they appear in the data value, and with the most significant bit of an octet of the data value aligned with the most
  significant bit of an octet of the contents octets.

X.690 8.7.3:
  8.7.3        The contents octets for the constructed encoding shall consist of zero, one, or more encodings.
        NOTE – Each such encoding includes identifier, length, and contents octets, and may include end-of-contents octets if it is constructed.

X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
/-- An OCTET STRING value under the tag of class `c` and number `n`
(X.690 8.7). Primitive in both rule sets; in BER also constructed, the value
being the concatenation of the nested OCTET STRING segments (8.7.3). DER:
primitive only (10.2). -/
inductive OctetStr : Rules → TagClass → Nat → Node → Bytes → Prop
  | prim {r : Rules} {c : TagClass} {n : Nat} {b : Bytes} : OctetStr r c n (.prim ⟨c, n⟩ b) b
  | cons {r : Rules} {c : TagClass} {n : Nat} {segs : List Node} {v : Bytes} :
      r = .ber → OctetSegs segs v → OctetStr r c n (.cons ⟨c, n⟩ segs) v

/- RFC text (verbatim):
X.690 8.7.3:
  8.7.3        The contents octets for the constructed encoding shall consist of zero, one, or more encodings.
        NOTE – Each such encoding includes identifier, length, and contents octets, and may include end-of-contents octets if it is constructed.
-/
inductive OctetSegs : List Node → Bytes → Prop
  | nil : OctetSegs [] []
  | cons {t : Node} {ts : List Node} {a b : Bytes} :
      OctetStr .ber .universal 4 t a → OctetSegs ts b → OctetSegs (t :: ts) (a ++ b)
end

/- RFC text (verbatim):
X.690 8.6.2:
  8.6.2        The contents octets for the primitive encoding shall contain an initial octet followed by zero, one or more subsequent
  octets.

X.690 8.6.2.2:
  8.6.2.2 The initial octet shall encode, as an unsigned binary integer with bit 1 as the least significant bit, the number of
  unused bits in the final subsequent octet. The number shall be in the range zero to seven.

X.690 8.6.2.3:
  8.6.2.3      If the bitstring is empty, there shall be no subsequent octets, and the initial octet shall be zero.

X.690 11.2.1:
  11.2.1      Each unused bit in the final octet of the encoding of a bit string value shall be set to zero.
-/
/-- Primitive BIT STRING contents. BER, X.690 8.6.2: the initial octet gives
the number of unused bits in the last octet, 0 to 7 (8.6.2.2); an empty bit
string is the single octet 0 (8.6.2.3); the unused bits may have any value.
DER: `BitStringContent`, whose unused bits are zero (11.2.1). -/
def BitContent : Rules → Bytes → List Bool → Prop
  | .der, content, v => BitStringContent false content v
  | .ber, content, v =>
    ∃ u rest, content = u :: rest ∧ u.toNat ≤ 7 ∧ (rest = [] → u.toNat = 0) ∧
      v = (rest.flatMap octetBits).take (8 * rest.length - u.toNat)

mutual
/- RFC text (verbatim):
X.690 8.6.1:
  8.6.1        The encoding of a bitstring value shall be either primitive or constructed at the option of the sender.
        NOTE – Where it is necessary to transfer part of a bit string before the entire bitstring is available, the constructed encoding is used.

X.690 8.6.4:
  8.6.4     To encode a bitstring value in this way, it is segmented. Each segment shall consist of a series of consecutive bits
  of the value, and with the possible exception of the last, shall contain a number of bits which is a multiple of eight. Each bit
  in the overall value shall be in precisely one segment, but there shall be no significance placed on the segment boundaries.
        NOTE – A segment may be of size zero, i.e. contain no bits.

X.690 10.2:
  10.2        String encoding forms
  For bitstring, octetstring and restricted character string types, the constructed form of encoding shall not be used. (Contrast
  with 8.23.6.)
-/
/-- A BIT STRING value under the tag of class `c` and number `n` (X.690
8.6). In BER also constructed from BIT STRING segments, each but the last a
whole number of octets (8.6.4). DER: primitive only (10.2). -/
inductive BitStr : Rules → TagClass → Nat → Node → List Bool → Prop
  | prim {r : Rules} {c : TagClass} {n : Nat} {b : Bytes} {v : List Bool} :
      BitContent r b v → BitStr r c n (.prim ⟨c, n⟩ b) v
  | cons {r : Rules} {c : TagClass} {n : Nat} {segs : List Node} {v : List Bool} :
      r = .ber → BitSegs segs v → BitStr r c n (.cons ⟨c, n⟩ segs) v

/- RFC text (verbatim):
X.690 8.6.4:
  8.6.4     To encode a bitstring value in this way, it is segmented. Each segment shall consist of a series of consecutive bits
  of the value, and with the possible exception of the last, shall contain a number of bits which is a multiple of eight. Each bit
  in the overall value shall be in precisely one segment, but there shall be no significance placed on the segment boundaries.
        NOTE – A segment may be of size zero, i.e. contain no bits.
-/
inductive BitSegs : List Node → List Bool → Prop
  | nil : BitSegs [] []
  | last {t : Node} {v : List Bool} : BitStr .ber .universal 3 t v → BitSegs [t] v
  | cons {t t' : Node} {ts : List Node} {v w : List Bool} :
      BitStr .ber .universal 3 t v → v.length % 8 = 0 → BitSegs (t' :: ts) w →
      BitSegs (t :: t' :: ts) (v ++ w)
end

/- RFC text (verbatim):
X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.

X.690 8.12.3:
  8.12.3       The order of data values need not be preserved by the encoding and subsequent decoding.
-/
/-- X.690 11.6 (DER only): the encodings of the components of a SET OF value
appear in ascending order (`PaddedLe`). BER: any order (8.12.3). -/
def SetOfOrder (r : Rules) (elems : List Node) : Prop :=
  r = .der → elems.Pairwise (fun a b => PaddedLe a.encode b.encode)

/- RFC text (verbatim):
X.690 8.20:
  8.20       Encoding of a relative object identifier value
     NOTE – The encoding of the object identifier components in a relative object identifier is the same as the encoding of components
     (after the second) in an object identifier.
-/
/-- X.690 8.20: nonempty, minimally encoded base-128 arcs. -/
def RelativeOidContent (b : Bytes) : Prop :=
  ∃ g gs, b = (g :: gs).flatten ∧ ∀ x, x ∈ g :: gs → SubidGroup x

/- RFC text (verbatim):
X.680 41.2:
  41.2      Table 9 lists the characters which can appear in the NumericString type and NumericString character
  abstract syntax.

                                                      Table 9 – NumericString
                                                     Name                  Graphic
                                                     Digits                0, 1, ... 9
                                                     Space                  (space)
-/
/-- A decimal digit octet. -/
def AsciiDigit (x : UInt8) : Prop := 48 ≤ x.toNat ∧ x.toNat ≤ 57

/- States no RFC rule: ISO 6093 decimal digits (ISO 6093 is not on disk); X.690 8.5.8 is quoted on RealContent. -/
/-- Decimal lexical components, ISO 6093 Sections 6 to 8. -/
def DecimalDigits (b : Bytes) : Prop := b ≠ [] ∧ ∀ x ∈ b, AsciiDigit x

/- States no RFC rule: ISO 6093 nonzero digit (ISO 6093 is not on disk). -/
def DecimalNonzero (b : Bytes) : Prop := ∃ x ∈ b, x ≠ 48

/- States no RFC rule: ISO 6093 sign (ISO 6093 is not on disk). -/
def DecimalSign (b : Bytes) : Prop := b = [] ∨ b = [43] ∨ b = [45]

/- States no RFC rule: ISO 6093 exponent (ISO 6093 is not on disk). -/
def DecimalExponent (b : Bytes) : Prop :=
  ∃ sign digits, b = sign ++ digits ∧ DecimalSign sign ∧ DecimalDigits digits ∧
    (¬ DecimalNonzero digits → sign = [43])

/- RFC text (verbatim):
X.690 8.5.8:
  8.5.8      When decimal encoding is used (bits 8 to 7 = 00), all the contents octets following the first contents octet form a
  field, as the term is used in ISO 6093, of a length chosen by the sender, and encoded according to ISO 6093. The choice of
  ISO 6093 number representation is specified by bits 6 to 1 of the first contents octet as follows:
             Bits 6 to 1      Number representation
             00 0001          ISO 6093 NR1 form
             00 0010          ISO 6093 NR2 form
             00 0011          ISO 6093 NR3 form
  The remaining values of bits 6 to 1 are reserved for further editions of this Recommendation | International Standard.

  There shall be no use of scaling factors specified in accompanying documentation (see ISO 6093).
        NOTE 1 – The recommendations in ISO 6093 concerning the use of at least one digit to the left of the decimal mark are also
        recommended in this Recommendation | International Standard, but are not mandatory.
        NOTE 2 – Use of the normalized form (see ISO 6093) is a sender's option, and has no significance.
-/
/-- ISO 6093 NR1, NR2 and NR3, with the X.690 8.5.2 requirement that zero
uses empty contents. Leading spaces, either decimal mark, and either case
of exponent mark are permitted by BER. -/
def DecimalReal (form : Nat) (b : Bytes) : Prop :=
  ∃ spaces sign whole fraction mark tail,
    (∀ x ∈ spaces, x = 32) ∧ DecimalSign sign ∧
    (∀ x ∈ whole, AsciiDigit x) ∧ (∀ x ∈ fraction, AsciiDigit x) ∧
    DecimalNonzero (whole ++ fraction) ∧
    b = spaces ++ sign ++ whole ++ mark ++ fraction ++ tail ∧
    ((form = 1 ∧ whole ≠ [] ∧ mark = [] ∧ fraction = [] ∧ tail = []) ∨
     (form = 2 ∧ (mark = [46] ∨ mark = [44]) ∧ tail = []) ∨
     (form = 3 ∧ (mark = [46] ∨ mark = [44]) ∧
       ∃ letter exponent, (letter = 69 ∨ letter = 101) ∧
         tail = letter :: exponent ∧ DecimalExponent exponent))

/- RFC text (verbatim):
X.690 11.3.2:
  11.3.2 If the encoding represents a real value whose base B is 10, then decimal encoding shall be used. In forming the
  encoding, the following applies:
-/
/-- X.690 11.3.2: the unique decimal REAL form under DER. -/
def DecimalRealDer (b : Bytes) : Prop :=
  ∃ sign first rest exponent,
    (sign = [] ∨ sign = [45]) ∧ AsciiDigit first ∧ first ≠ 48 ∧
    (∀ x ∈ rest, AsciiDigit x) ∧
    (∀ last initial, first :: rest = initial ++ [last] → last ≠ 48) ∧
    b = sign ++ (first :: rest) ++ [46, 69] ++ exponent ∧
    (exponent = [43, 48] ∨
      ∃ esign ef er, (esign = [] ∨ esign = [45]) ∧
        exponent = esign ++ (ef :: er) ∧ AsciiDigit ef ∧ ef ≠ 48 ∧
        ∀ x ∈ er, AsciiDigit x)

/- RFC text (verbatim):
X.690 8.5.6:
  8.5.6        Bit 8 of the first contents octet shall be set as follows:
               a)    if bit 8 = 1, then the binary encoding specified in 8.5.7 applies;

             b)   if bit 8 = 0 and bit 7 = 0, then the decimal encoding specified in 8.5.8 applies;
             c)   if bit 8 = 0 and bit 7 = 1, then either a "SpecialRealValue" (see Rec. ITU-T X.680 | ISO/IEC 8824-1) or the
                  value minus zero is encoded as specified in 8.5.9.

X.690 8.5.7:
  8.5.7      When binary encoding is used (bit 8 = 1), then if the mantissa M is non-zero, it shall be represented by a sign S, a
  positive integer value N and a binary scaling factor F, such that:
                                                          M = S  N  2F
                                                          0F<4
                                                          S = +1 or –1
      NOTE – The binary scaling factor F is required under certain circumstances in order to align the implied point of the mantissa to the
      position required by the encoding rules of this subclause. This alignment cannot always be achieved by modification of the exponent
      E. If the base B' used for encoding is 8 or 16, the implied point can only be moved in steps of 3 or 4 bits, respectively, by changing the
      component E. Therefore, values of the binary scaling factor F other than zero may be required in order to move the implied point to the
      required position.
-/
/-- X.690 8.5.6: binary REAL exponent and unsigned mantissa. Only the
long exponent form requires minimal signed contents under BER. -/
def BinaryRealParts (first : UInt8) (tail exponent mantissa : Bytes) : Prop :=
  first.toNat ≥ 128 ∧ first.toNat / 16 % 4 < 3 ∧ bigEndian mantissa > 0 ∧
  ((first.toNat % 4 < 3 ∧ exponent.length = first.toNat % 4 + 1 ∧
      tail = exponent ++ mantissa) ∨
   (first.toNat % 4 = 3 ∧ ∃ (size : UInt8),
      size.toNat ≥ 1 ∧ exponent.length = size.toNat ∧
      tail = size :: (exponent ++ mantissa) ∧ IntegerContentOk exponent))

/- RFC text (verbatim):
X.690 8.5:
  8.5          Encoding of a real value
  8.5.1        The encoding of a real value shall be primitive.
  8.5.2        If the real value is the value plus zero, there shall be no contents octets in the encoding.
  8.5.3        If the real value is the value minus zero, then it shall be encoded as specified in 8.5.9.
  8.5.4      For a non-zero real value, if the base of the abstract value is 10, then the base of the encoded value shall be 10, and
  if the base of the abstract value is 2 the base of the encoded value shall be 2, 8 or 16 as a sender's option.
  8.5.5     If the real value is non-zero, then the base used for the encoding shall be B' as specified in 8.5.4. If B' is 2, 8 or 16,
  a binary encoding, specified in 8.5.7, shall be used. If B' is 10, a character encoding, specified in 8.5.8, shall be used.
  8.5.6        Bit 8 of the first contents octet shall be set as follows:
               a)    if bit 8 = 1, then the binary encoding specified in 8.5.7 applies;

             b)   if bit 8 = 0 and bit 7 = 0, then the decimal encoding specified in 8.5.8 applies;
             c)   if bit 8 = 0 and bit 7 = 1, then either a "SpecialRealValue" (see Rec. ITU-T X.680 | ISO/IEC 8824-1) or the
                  value minus zero is encoded as specified in 8.5.9.
  8.5.7      When binary encoding is used (bit 8 = 1), then if the mantissa M is non-zero, it shall be represented by a sign S, a
  positive integer value N and a binary scaling factor F, such that:
                                                          M = S  N  2F
                                                          0F<4
                                                          S = +1 or –1
      NOTE – The binary scaling factor F is required under certain circumstances in order to align the implied point of the mantissa to the
      position required by the encoding rules of this subclause. This alignment cannot always be achieved by modification of the exponent
      E. If the base B' used for encoding is 8 or 16, the implied point can only be moved in steps of 3 or 4 bits, respectively, by changing the
      component E. Therefore, values of the binary scaling factor F other than zero may be required in order to move the implied point to the
      required position.

  8.5.7.1    Bit 7 of the first contents octets shall be 1 if S is –1 and 0 otherwise.
  8.5.7.2    Bits 6 to 5 of the first contents octets shall encode the value of the base B' as follows:
             Bits 6 to 5      Base
             00               base 2
             01               base 8
             10               base 16
             11               Reserved for further editions of this Recommendation | International Standard.
  8.5.7.3 Bits 4 to 3 of the first contents octet shall encode the value of the binary scaling factor F as an unsigned binary
  integer.
  8.5.7.4    Bits 2 to 1 of the first contents octet shall encode the format of the exponent as follows:
             a)   if bits 2 to 1 are 00, then the second contents octet encodes the value of the exponent as a two's complement
                  binary number;
             b)   if bits 2 to 1 are 01, then the second and third contents octets encode the value of the exponent as a two's
                  complement binary number;
             c)   if bits 2 to 1 are 10, then the second, third and fourth contents octets encode the value of the exponent as a
                  two's complement binary number;
             d)   if bits 2 to 1 are 11, then the second contents octet encodes the number of octets, X say, (as an unsigned binary
                  number) used to encode the value of the exponent, and the third up to the (X plus 3) th (inclusive) contents
                  octets encode the value of the exponent as a two's complement binary number; the value of X shall be at least
                  one; the first nine bits of the transmitted exponent shall not be all zeros or all ones.
  8.5.7.5    The remaining contents octets encode the value of the integer N (see 8.5.7) as an unsigned binary number.
      NOTE 1 – For non-canonical BER there is no requirement for floating point normalization of the mantissa. This allows an implementer
      to transmit octets containing the mantissa without performing shift functions on the mantissa in memory. In the Canonical Encoding
      Rules and the Distinguished Encoding Rules normalization is specified and the mantissa (unless it is 0) needs to be repeatedly shifted
      until the least significant bit is a 1.
      NOTE 2 – This representation of real numbers is very different from the formats normally used in floating point hardware, but has been
      designed to be easily converted to and from such formats (see Annex C).

  8.5.8      When decimal encoding is used (bits 8 to 7 = 00), all the contents octets following the first contents octet form a
  field, as the term is used in ISO 6093, of a length chosen by the sender, and encoded according to ISO 6093. The choice of
  ISO 6093 number representation is specified by bits 6 to 1 of the first contents octet as follows:
             Bits 6 to 1      Number representation
             00 0001          ISO 6093 NR1 form
             00 0010          ISO 6093 NR2 form
             00 0011          ISO 6093 NR3 form
  The remaining values of bits 6 to 1 are reserved for further editions of this Recommendation | International Standard.

  There shall be no use of scaling factors specified in accompanying documentation (see ISO 6093).
        NOTE 1 – The recommendations in ISO 6093 concerning the use of at least one digit to the left of the decimal mark are also
        recommended in this Recommendation | International Standard, but are not mandatory.
        NOTE 2 – Use of the normalized form (see ISO 6093) is a sender's option, and has no significance.

  8.5.9    When "SpecialRealValues" or minus zero are to be encoded (bits 8 to 7 = 01), there shall be only one contents octet,
  with values as follows:
               01000000         Value is PLUS-INFINITY
               01000001         Value is MINUS-INFINITY
               01000010         Value is NOT-A-NUMBER
               01000011         Value is minus zero
  All other values having bits 8 and 7 equal to 0 and 1 respectively are reserved for addenda to this Recommendation |
  International Standard.

X.690 11.3:
  11.3        Real values
  11.3.1 If the encoding represents a real value whose base B is 2, then binary encoding employing base 2 shall be used.
  Before encoding, the mantissa M and exponent E are chosen so that M is either 0 or is odd.
       NOTE – This is necessary because the same real value can be regarded as both {M, 2, E} and {M', 2, E'} with M  M' if, for some non-
       zero integer n:
                                                          M' = M  2–n
                                                          E' = E + n
  In encoding the value, the binary scaling factor F shall be zero, and M and E shall each be represented in the fewest octets
  necessary.
  11.3.2 If the encoding represents a real value whose base B is 10, then decimal encoding shall be used. In forming the
  encoding, the following applies:
  11.3.2.1 The ISO 6093 NR3 form shall be used (see 8.5.8).
  11.3.2.2 SPACE shall not be used within the encoding.
  11.3.2.3 If the real value is negative, then it shall begin with a MINUS SIGN (–), otherwise, it shall begin with a digit.
  11.3.2.4 Neither the first nor the last digit of the mantissa may be a 0.
  11.3.2.5 The last digit in the mantissa shall be immediately followed by FULL STOP (.), followed by the exponent-mark "E".
  11.3.2.6 If the exponent has the value 0, it shall be written "+0", otherwise the exponent's first digit shall not be zero, and
  PLUS SIGN shall not be used.
-/
/-- X.690 8.5 and 11.3: zero; the special values PLUS-INFINITY,
MINUS-INFINITY, NOT-A-NUMBER and minus zero (8.5.9); binary and decimal
REAL. -/
def RealContent (r : Rules) (b : Bytes) : Prop :=
  b = [] ∨ b = [64] ∨ b = [65] ∨ b = [66] ∨ b = [67] ∨
  (∃ first tail exponent mantissa, b = first :: tail ∧
    BinaryRealParts first tail exponent mantissa ∧
    (r = .der → first.toNat / 4 % 16 = 0 ∧ IntegerContentOk exponent ∧
      (first.toNat % 4 = 3 → exponent.length ≥ 4) ∧
      ∃ head rest, mantissa = head :: rest ∧ head ≠ 0 ∧ bigEndian mantissa % 2 = 1)) ∨
  (∃ first tail, b = first :: tail ∧ DecimalReal first.toNat tail ∧
    (r = .der → first = 3 ∧ DecimalRealDer tail))

/- States no RFC rule: the value of decimal digit octets. -/
/-- The value of decimal digit octets. -/
def decimalValue (b : Bytes) : Nat :=
  b.foldl (fun n x => 10 * n + (x.toNat - 48)) 0

/- States no RFC rule: a run of decimal digits of a given length. -/
def TimeDigits (size : Nat) (b : Bytes) : Prop :=
  b.length = size ∧ ∀ x ∈ b, AsciiDigit x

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
/-- Signed UTC offsets. GeneralizedTime additionally permits integral-hour
offsets without the minute component. -/
def TimeOffset (wholeHours : Bool) (b : Bytes) : Prop :=
  ∃ sign hours minutes, (sign = 43 ∨ sign = 45) ∧ b = sign :: (hours ++ minutes) ∧
    TimeDigits 2 hours ∧ decimalValue hours ≤ 23 ∧
    ((TimeDigits 2 minutes ∧ decimalValue minutes ≤ 59) ∨
      (wholeHours = true ∧ minutes = []))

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
-/
/-- UTCTime contents under BER (X.680 47.3): YYMMDD, hhmm, optional ss,
then Z or an offset. The two-digit year leaves the century open; a date is
possible when it is valid in a year 2000 to 2099. DER: `UtcTimeContent`. -/
def UtcTimeBer (b : Bytes) : Prop :=
  ∃ year month day hours minutes seconds zone,
    b = year ++ month ++ day ++ hours ++ minutes ++ seconds ++ zone ∧
    TimeDigits 2 year ∧ TimeDigits 2 month ∧ TimeDigits 2 day ∧
    ValidDate (2000 + decimalValue year) (decimalValue month) (decimalValue day) ∧
    TimeDigits 2 hours ∧ decimalValue hours ≤ 23 ∧
    TimeDigits 2 minutes ∧ decimalValue minutes ≤ 59 ∧
    (seconds = [] ∨ (TimeDigits 2 seconds ∧ decimalValue seconds ≤ 59)) ∧
    (zone = [90] ∨ TimeOffset false zone)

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
/-- GeneralizedTime contents under BER (X.680 46.3): calendar date, a time
with hour, minute or second precision, optional decimal fraction, and an
optional UTC designator or offset. DER: `GenTimeContent`. -/
def GenTimeBer (b : Bytes) : Prop :=
  ∃ year month day hours minutes seconds fraction zone,
    b = year ++ month ++ day ++ hours ++ minutes ++ seconds ++ fraction ++ zone ∧
    TimeDigits 4 year ∧ TimeDigits 2 month ∧ TimeDigits 2 day ∧
    ValidDate (decimalValue year) (decimalValue month) (decimalValue day) ∧
    TimeDigits 2 hours ∧ decimalValue hours ≤ 23 ∧
    (minutes = [] ∨ (TimeDigits 2 minutes ∧ decimalValue minutes ≤ 59)) ∧
    (seconds = [] ∨ (minutes ≠ [] ∧ TimeDigits 2 seconds ∧ decimalValue seconds ≤ 60)) ∧
    (fraction = [] ∨ ∃ mark digits, (mark = 44 ∨ mark = 46) ∧
      fraction = mark :: digits ∧ DecimalDigits digits) ∧
    (zone = [] ∨ zone = [90] ∨ TimeOffset true zone)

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
/-- UTCTime contents under the rules `r`. -/
def UtcTimeOk : Rules → Bytes → Prop
  | .der, b => ∃ t, UtcTimeContent b t
  | .ber, b => UtcTimeBer b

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
/-- GeneralizedTime contents under the rules `r`. -/
def GenTimeOk : Rules → Bytes → Prop
  | .der, b => ∃ t, GenTimeContent b t
  | .ber, b => GenTimeBer b

/- RFC text (verbatim):
X.690 8.23.5:
  8.23.5 For restricted character strings apart from UniversalString, UTF8String and BMPString, the octet string shall
  contain the octets specified in ISO/IEC 2022 for encodings in an 8-bit environment, using the escape sequence and character
  codings registered in accordance with ISO/IEC 2375.
  8.23.5.1 An escape sequence shall not be used unless it is one of those specified by one of the registration numbers used to
  define the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  8.23.5.2 At the start of each string, certain registration numbers shall be assumed to be designated as G0 and/or C0 and/or
  C1, and invoked (using the terminology of ISO/IEC 2022). These are specified for each type in Table 3, together with the
  assumed escape sequence they imply.

                                                  Table 3 – Use of escape sequences

                                        Assumed G0         Assumed C0 & C1             Assumed escape
                                                                                                                   Explicit escape
                 Type                   (Registration        (Registration               sequence(s)
                                                                                       and locking shift             sequences
                                          number)              number)
                                                                                                                      allowed?
                                                                                      (where applicable)

           NumericString                      6                   None            ESC 2/8 4/2 LS0                        No
         PrintableString                      6                   None            ESC 2/8 4/2 LS0                        No
           TeletexString                    102                  106 (C0)         ESC 2/8 7/5 LS0                        Yes
            (T61String)                                          107 (C1)         ESC 2/1 4/5
                                                                                  ESC 2/2 4/8
           VideotexString                   102                  1 (C0)           ESC 2/8 7/5 LS0                        Yes
                                                                 73 (C1)          ESC 2/1 4/0
                                                                                  ESC 2/2 4/1
           VisibleString                      6                   None            ESC 2/8 4/2 LS0                        No
           (ISO646String)
              IA5String                       6                   1 (C0)          ESC 2/8 4/2 LS0                        No
                                                                                  ESC 2/1 4/0
           GraphicString                      6                   None            ESC 2/8 4/2 LS0                        Yes
           GeneralString                      6                   1 (C0)          ESC 2/8 4/2 LS0                        Yes
                                                                                  ESC 2/1 4/0
       NOTE – Many of the commonly used characters (for example, A-Z) appear in a number of character repertoires with individual
       registration numbers and escape sequences. Where ASN.1 types allow escape sequences, a number of encodings may be possible for
       a particular character string (see also 7.3).

  8.23.5.3 Certain character string types shall not contain explicit escape sequences in their encodings; in all other cases, any
  escape sequence allowed by 8.23.5.1 can appear at any time, including at the start of the encoding. Table 3 lists the types for
  which explicit escape sequences are allowed.
  8.23.5.4 Announcers shall not be used unless explicitly permitted by the user of ASN.1.
       NOTE – The choice of ASN.1 type provides a limited form of announcer functionality. Specific application protocols may choose to
       carry announcers in other protocol elements, or to specify in detail the manner of use of announcers.

  EXAMPLE
  With the ASN.1 type definition:
  Name ::= VisibleString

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
-/
/-- Contents of a character string type that the International Register
defines, of type `T`, read with the register `reg`: X.690 8.23.5 under BER,
the one coding X.690 11.4 and 7.4 leave under DER. -/
def RegisterString (r : Rules) (reg : Charsets.Iso2022.Register)
    (T : Charsets.Iso2022.StringType) (b : Bytes) : Prop :=
  match r with
  | .ber => Charsets.Iso2022.IsBer reg T (b.map UInt8.toNat)
  | .der => Charsets.Iso2022.IsDer reg T (b.map UInt8.toNat)

instance (r : Rules) (reg : Charsets.Iso2022.Register) (T : Charsets.Iso2022.StringType)
    (b : Bytes) : Decidable (RegisterString r reg T b) := by
  unfold RegisterString
  cases r <;> infer_instance

/- RFC text (verbatim):
X.690 8.23:
  8.23       Encoding for values of the restricted character string types
  8.23.1     The data value consists of a string of characters from the character set specified in the ASN.1 type definition.
  8.23.2     Each data value shall be encoded independently of other data values of the same type.

  8.23.3      Each character string type shall be encoded as if it had been declared:
  [UNIVERSAL x] IMPLICIT OCTET STRING

  where x is the number of the universal class tag assigned to the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  The value of the octet string is specified in 8.23.4 and 8.23.5.
  8.23.4 Where a character string type is specified in Rec. ITU-T X.680 | ISO/IEC 8824-1 by direct reference to an
  enumerating table (NumericString and PrintableString), the value of the octet string shall be that specified in 8.23.5
  for a VisibleString type with the same character string value.
  8.23.5 For restricted character strings apart from UniversalString, UTF8String and BMPString, the octet string shall
  contain the octets specified in ISO/IEC 2022 for encodings in an 8-bit environment, using the escape sequence and character
  codings registered in accordance with ISO/IEC 2375.
  8.23.5.1 An escape sequence shall not be used unless it is one of those specified by one of the registration numbers used to
  define the character string type in Rec. ITU-T X.680 | ISO/IEC 8824-1.
  8.23.5.2 At the start of each string, certain registration numbers shall be assumed to be designated as G0 and/or C0 and/or
  C1, and invoked (using the terminology of ISO/IEC 2022). These are specified for each type in Table 3, together with the
  assumed escape sequence they imply.

                                                  Table 3 – Use of escape sequences

                                        Assumed G0         Assumed C0 & C1             Assumed escape
                                                                                                                   Explicit escape
                 Type                   (Registration        (Registration               sequence(s)
                                                                                       and locking shift             sequences
                                          number)              number)
                                                                                                                      allowed?
                                                                                      (where applicable)

           NumericString                      6                   None            ESC 2/8 4/2 LS0                        No
         PrintableString                      6                   None            ESC 2/8 4/2 LS0                        No
           TeletexString                    102                  106 (C0)         ESC 2/8 7/5 LS0                        Yes
            (T61String)                                          107 (C1)         ESC 2/1 4/5
                                                                                  ESC 2/2 4/8
           VideotexString                   102                  1 (C0)           ESC 2/8 7/5 LS0                        Yes
                                                                 73 (C1)          ESC 2/1 4/0
                                                                                  ESC 2/2 4/1
           VisibleString                      6                   None            ESC 2/8 4/2 LS0                        No
           (ISO646String)
              IA5String                       6                   1 (C0)          ESC 2/8 4/2 LS0                        No
                                                                                  ESC 2/1 4/0
           GraphicString                      6                   None            ESC 2/8 4/2 LS0                        Yes
           GeneralString                      6                   1 (C0)          ESC 2/8 4/2 LS0                        Yes
                                                                                  ESC 2/1 4/0
       NOTE – Many of the commonly used characters (for example, A-Z) appear in a number of character repertoires with individual
       registration numbers and escape sequences. Where ASN.1 types allow escape sequences, a number of encodings may be possible for
       a particular character string (see also 7.3).

  8.23.5.3 Certain character string types shall not contain explicit escape sequences in their encodings; in all other cases, any
  escape sequence allowed by 8.23.5.1 can appear at any time, including at the start of the encoding. Table 3 lists the types for
  which explicit escape sequences are allowed.
  8.23.5.4 Announcers shall not be used unless explicitly permitted by the user of ASN.1.
       NOTE – The choice of ASN.1 type provides a limited form of announcer functionality. Specific application protocols may choose to
       carry announcers in other protocol elements, or to specify in detail the manner of use of announcers.

  EXAMPLE
  With the ASN.1 type definition:
  Name ::= VisibleString

  a value:
  "Jones"

  can be encoded (primitive form) as:
             VisibleString      Length           Contents
             1A16               0516             4A6F6E657316
  or (constructor form, definite length) as:
             VisibleString      Length           Contents
             3A16               0916
                                                 OctetString           Length         Contents
                                                 0416                  0316           4A6F6E16
                                                 OctetString           Length         Contents
                                                 0416                  0216           657316
  or (constructor form, indefinite length) as:
             VisibleString      Length           Contents
             3A16               8016
                                                 OctetString           Length         Contents
                                                 0416                  0316           4A6F6E16
                                                 OctetString           Length         Contents
                                                 0416                  0216           657316
                                                 EOC                   Length
                                                 0016                  0016
  8.23.6 The above example illustrates three of the (many) possible forms available as a sender's option. Receivers are
  required to handle all permitted forms (see 7.3).
  8.23.7 For the UniversalString type, the octet string shall contain the octets specified in ISO/IEC 10646, using the 4-
  octet canonical form (see 13.2 of ISO/IEC 10646). Signatures shall not be used. Control functions may be used provided they
  satisfy the restrictions imposed by 8.23.9.
  8.23.8 For the BMPString type, the octet string shall contain the octets specified in ISO/IEC 10646, using the 2-octet BMP
  form (see 13.1 of ISO/IEC 10646). Signatures shall not be used. Control functions may be used provided they satisfy the
  restrictions imposed by 8.23.9.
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

  8.23.10 For the UTF8String type, the octet string shall contain the octets specified in ISO/IEC 10646, Annex D. Announcers
  and escape sequences shall not be used, and each character shall be encoded in the smallest number of octets available for that
  character.
-/
/-- X.690 8.23: the contents of the character string types. The types with a
fixed repertoire are `StringContent` in both rule sets; TeletexString is
`TeletexContent` under DER. The other register-defined types (7
ObjectDescriptor, 21 VideotexString, 25 GraphicString, 27 GeneralString) are
read with the register `reg`. -/
def CharacterContent (r : Rules) (reg : Charsets.Iso2022.Register) (tag : Nat) (b : Bytes) :
    Prop :=
  match tag with
  | 7 | 25 => RegisterString r reg Charsets.Iso2022.graphic b
  | 20 => RegisterString r Charsets.Iso2022.held Charsets.Iso2022.teletex b
  | 21 => RegisterString r reg Charsets.Iso2022.videotex b
  | 27 => RegisterString r reg Charsets.Iso2022.general b
  | 12 => ∃ chars, StringContent .utf8 b chars
  | 18 => ∃ chars, StringContent .numeric b chars
  | 19 => ∃ chars, StringContent .printable b chars
  | 22 => ∃ chars, StringContent .ia5 b chars
  | 26 => ∃ chars, StringContent .visible b chars
  | 28 => ∃ chars, StringContent .universal b chars
  | 30 => ∃ chars, StringContent .bmp b chars
  | _ => True

/- RFC text (verbatim):
X.690 8.18:
  8.18        Encoding of a value of the external type
  8.18.1 The encoding of a value of the external type shall be the BER encoding of the following sequence type, assumed to
  be defined in an environment of EXPLICIT TAGS, with a value as specified in the subclauses below:
  [UNIVERSAL 8] IMPLICIT SEQUENCE {
                     direct-reference                                 OBJECT IDENTIFIER OPTIONAL,
                     indirect-reference                               INTEGER OPTIONAL,
                     data-value-descriptor                            ObjectDescriptor OPTIONAL,
                     encoding                                         CHOICE {
                     single-ASN1-type                                       [0] ABSTRACT-SYNTAX.&Type,
                     octet-aligned                                           [1] IMPLICIT OCTET STRING,
                     arbitrary                                               [2] IMPLICIT BIT STRING } }
     NOTE – This sequence type differs from that in Rec. ITU-T X.680 | ISO/IEC 8824-1 for historical reasons.

  8.18.2 The value of the fields depends on the abstract value being transmitted, which is a value of the type specified in
-/
/-- X.690 8.18 and Table 2: EXTERNAL requires a syntax reference, an
optional object descriptor, and exactly one encoding alternative. -/
def ExternalNode (r : Rules) (t : Node) : Prop :=
  ∃ direct indirect descriptor encoding,
    t = .cons (Tag.univ 8) (direct ++ indirect ++ descriptor ++ [encoding]) ∧
    (direct = [] ∨ ∃ x o, direct = [x] ∧ OidNode x o) ∧
    (indirect = [] ∨ ∃ x i, indirect = [x] ∧ UIntNode x i) ∧
    (direct ≠ [] ∨ indirect ≠ []) ∧
    (descriptor = [] ∨ ∃ x b, descriptor = [x] ∧ OctetStr r .universal 7 x b) ∧
    ((∃ x, encoding = .cons ⟨.contextSpecific, 0⟩ [x]) ∨
      (∃ b, OctetStr r .contextSpecific 1 encoding b) ∨
      (∃ bits, BitStr r .contextSpecific 2 encoding bits))

/- States no RFC rule: an OBJECT IDENTIFIER under a context-specific tag; the contents rule is OidContent. -/
/-- An OBJECT IDENTIFIER under a context-specific tag. -/
def CtxOid (n : Nat) (t : Node) : Prop :=
  ∃ (o : Oid) (c : Bytes), o.valid ∧ t = .prim ⟨.contextSpecific, n⟩ c ∧ OidContent c o.arcs

/- RFC text (verbatim):
X.680 36.5:
  36.5     The associated type for value definition and subtyping, assuming an automatic tagging environment, is (with
  normative comments):
  SEQUENCE {
  identification                            CHOICE {
             syntaxes                              SEQUENCE {
                  abstract                            OBJECT IDENTIFIER,
                  transfer                            OBJECT IDENTIFIER }
                 -- Abstract and transfer syntax object identifiers --,
                 syntax                                     OBJECT IDENTIFIER
                 -- A single object identifier for identification of the abstract
                 -- and transfer syntaxes --,
                 presentation-context-id                    INTEGER
                 -- (Applicable only to OSI environments)
                 -- The negotiated OSI presentation context identifies the
                 -- abstract and transfer syntaxes --,
                 context-negotiation                        SEQUENCE {
                 presentation-context-id                    INTEGER,
                 transfer-syntax                            OBJECT IDENTIFIER }
                 -- (Applicable only to OSI environments)
                 -- Context-negotiation in progress, presentation-context-id
                 -- identifies only the abstract syntax
                 -- so the transfer syntax shall be specified --,
                 transfer-syntax                            OBJECT IDENTIFIER
                 -- The type of the value (for example, specification that it is
                 -- the value of an ASN.1 type)
                 -- is fixed by the application designer (and hence known to both
                 -- sender and receiver). This
                 -- case is provided primarily to support
                 -- selective-field-encryption (or other encoding
                 -- transformations) of an ASN.1 type --,
                 fixed                                      NULL
                 -- The data value is the value of a fixed ASN.1 type (and hence
                 -- known to both sender
                 -- and receiver) -- },
            data-value-descriptor                      ObjectDescriptor OPTIONAL
                 -- This provides human-readable identification of the class of the
                 -- value --,
  data-value                                OCTET STRING }
  ( WITH COMPONENTS {
            ... ,
            data-value-descriptor ABSENT } )
     NOTE – The embedded-pdv type does not allow the inclusion of a data-value-descriptor value. However, the definition of
     the associated type provided here underlies the commonalities which exist between the embedded-pdv type, the external type and
     the unrestricted character string type.

X.680 44.5:
  44.5     The associated type for value definition and subtyping, assuming an automatic tagging environment, is (with
  normative comments):
  SEQUENCE {
  identification                               CHOICE {
             syntaxes                                 SEQUENCE {
                  abstract                               OBJECT IDENTIFIER,
                  transfer                               OBJECT IDENTIFIER }
                                -- Abstract and transfer syntax object identifiers --,
                   syntax                                            OBJECT IDENTIFIER
                                -- A single object identifier for identification of the
                                -- abstract and transfer syntaxes --,
              presentation-context-id                           INTEGER
                                -- (Applicable only to OSI environments)
                                -- The negotiated OSI presentation context identifies the
                                -- abstract and transfer syntaxes --,
                   context-negotiation                               SEQUENCE {
                   presentation-context-id                           INTEGER,
                   transfer-syntax                                   OBJECT IDENTIFIER }
                   -- (Applicable only to OSI environments)
                   -- Context-negotiation in progress, presentation-context-id
                   -- identifies only the
                   -- abstract-syntax, so the transfer syntax shall be specified --,
                   transfer-syntax                                          OBJECT IDENTIFIER
                   -- The type of the value (for example, specification that it is
                   -- the value of an ASN.1 type) is fixed by the application
                   -- designer (and hence known to both sender and receiver). This
                   -- case is provided primarily to support
                   -- selective-field-encryption (or other encoding
                   -- transformations) of an ASN.1 type --,
                   fixed                                                    NULL

                   -- The data value is the value of a fixed ASN.1 type (and hence
                   -- known to both sender and receiver) -- },
             data-value-descriptor                       ObjectDescriptor OPTIONAL
                   -- This provides human-readable identification of the class of
                   -- the value --,
  string-value                              OCTET STRING }
  ( WITH COMPONENTS {
             ... ,
             data-value-descriptor ABSENT } )
      NOTE – The unrestricted character string type does not allow the inclusion of a data-value-descriptor value together with
      the identification. However, the definition of the associated type provided here underlies the commonalities which exist
      between the embedded-pdv type, the external type and the unrestricted character string type.
-/
/-- X.680 36.5 and 44.5: the automatically tagged identification CHOICE of
EMBEDDED PDV and CHARACTER STRING, which X.690 8.17 and 8.24 encode. -/
def IdentificationNode (t : Node) : Prop :=
  (∃ (a b : Node), t = .cons ⟨.contextSpecific, 0⟩ [a, b] ∧ CtxOid 0 a ∧ CtxOid 1 b) ∨
  CtxOid 1 t ∨
  (∃ i, IntNode .contextSpecific 2 t i) ∨
  (∃ (a b : Node) (i : Int), t = .cons ⟨.contextSpecific, 3⟩ [a, b] ∧
    IntNode .contextSpecific 0 a i ∧ CtxOid 1 b) ∨
  CtxOid 4 t ∨
  t = .prim ⟨.contextSpecific, 5⟩ []

/- RFC text (verbatim):
X.690 8.17:
  8.17        Encoding of a value of the embedded-pdv type
  8.17.1  The encoding of a value of the embedded-pdv type shall be the BER encoding of the type as defined in 36.5 of Rec.
  ITU-T X.680 | ISO/IEC 8824-1.
  8.17.2     The contents of the data-value OCTET STRING shall be the encoding of the abstract data value of the embedded-
  pdv type [see 36.3 a) in Rec. ITU-T X.680 | ISO/IEC 8824-1] using the identified transfer syntax, and the value of all other fields
  shall be the same as the values appearing in the abstract value.

X.690 8.24:
  8.24       Encoding for values of the unrestricted character string type
  8.24.1    The encoding of a value of the unrestricted character string type shall be the BER encoding of the type as defined in
-/
/-- X.680 36.5 and 44.5 leave out data-value-descriptor in these two types;
automatic tagging gives the data value tag two. -/
def EmbeddedNode (r : Rules) (t : Node) : Prop :=
  ∃ identification value b,
    t = .cons (Tag.univ t.num) [.cons ⟨.contextSpecific, 0⟩ [identification], value] ∧
    IdentificationNode identification ∧ OctetStr r .contextSpecific 2 value b

/- RFC text (verbatim):
X.690 10.3:
  10.3        Set components
  The encodings of the component values of a set value shall appear in an order determined by their tags as specified in 8.6 of
  Rec. ITU-T X.680 | ISO/IEC 8824-1.
       NOTE – Where a component of the set is an untagged choice type, the location of that component in the ordering will depend on the
       tag of the choice component being encoded.

X.690 11.6:
  11.6      Set-of components
  The encodings of the component values of a set-of value shall appear in ascending order, the encodings being compared as
  octet strings with the shorter components being padded at their trailing end with 0-octets.
     NOTE – The padding octets are for comparison purposes only and do not appear in the encodings.
-/
/-- X.690 10.3 and 11.6: without the type, universal 17 can be either SET
(ordered by tag, `Tag.lt`) or SET OF (ordered by encodings). These are the
two possible DER orders. -/
def UntypedSetOrder (r : Rules) (children : List Node) : Prop :=
  SetOfOrder r children ∨ (r = .der → children.Pairwise (fun a b => Tag.lt a.tag b.tag))

/- RFC text (verbatim):
X.680 8.4 Table 1:
  8.4        Table 1 summarizes the assignment of tags in the universal class which are specified in this Recommendation
  | International Standard.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
/-- X.690 clauses 8, 10 and 11: a value read without its type still obeys the
rules of its universal tag. -/
def UniversalNode (r : Rules) (reg : Charsets.Iso2022.Register) (t : Node) : Prop :=
  if t.cls ≠ .universal then True else
  match t.num with
  | 0 | 14 | 15 => False
  | 1 => ∃ x, t = .prim (Tag.univ 1) [x] ∧ (r = .der → x = 0 ∨ x = 255)
  | 2 | 10 => ∃ b, t = .prim (Tag.univ t.num) b ∧ IntegerContentOk b
  | 3 => ∃ bits, BitStr r .universal 3 t bits
  | 4 => ∃ b, OctetStr r .universal 4 t b
  | 5 => NullNode t
  | 6 => ∃ o, OidNode t o
  | 13 => ∃ b, t = .prim (Tag.univ 13) b ∧ RelativeOidContent b
  | 8 => ExternalNode r t
  | 11 | 29 => EmbeddedNode r t
  | 16 => ∃ children, t = .cons (Tag.univ 16) children
  | 17 => ∃ children, t = .cons (Tag.univ 17) children ∧ UntypedSetOrder r children
  | 9 => ∃ b, t = .prim (Tag.univ 9) b ∧ RealContent r b
  | 23 => ∃ b, OctetStr r .universal 23 t b ∧ UtcTimeOk r b
  | 24 => ∃ b, OctetStr r .universal 24 t b ∧ GenTimeOk r b
  | 7 | 12 | 18 | 19 | 20 | 21 | 22 | 25 | 26 | 27 | 28 | 30 =>
      ∃ b, OctetStr r .universal t.num t b ∧ CharacterContent r reg t.num b
  | _ => False

mutual
/- RFC text (verbatim):
X.690 8.1.4:
  8.1.4      Contents octets
  The contents octets shall consist of zero, one or more octets, and shall encode the data value as specified in subsequent clauses.
      NOTE – The contents octets depend on the type of the data value; subsequent clauses follow the same sequence as the definition of
      types in ASN.1.

X.690 8.15:
  8.15      Encoding of an open type
  The value of an open type is also a value of some (other) ASN.1 type. The encoding of such a value shall be the complete
  encoding herein specified for the value considered as being of that other type.
-/
/-- X.690 8.1.4 and 8.15: the same rules apply inside constructed values,
including open types, unknown parameters and attributes. -/
def Node.intrinsic (r : Rules) (reg : Charsets.Iso2022.Register) (t : Node) : Prop :=
  UniversalNode r reg t ∧ match t with
    | .prim _ _ => True
    | .cons _ children => Node.intrinsicList r reg children

/- States no RFC rule: Node.intrinsic over a list. -/
def Node.intrinsicList (r : Rules) (reg : Charsets.Iso2022.Register) : List Node → Prop
  | [] => True
  | t :: ts => t.intrinsic r reg ∧ Node.intrinsicList r reg ts
end

/- RFC text (verbatim):
X.690 10:
  10        Distinguished encoding rules
  The encoding of a data values employed by the distinguished encoding rules is the basic encoding described in clause 8,
  together with the following restrictions and those also listed in clause 11.

X.690 8.1.4:
  8.1.4      Contents octets
  The contents octets shall consist of zero, one or more octets, and shall encode the data value as specified in subsequent clauses.
-/
/-- `t` is a DER encoding tree (`NodeEncodes .der`: minimal definite
lengths, no UNIVERSAL 0) in which every universal value, at any depth, has
the DER contents of its type (`Node.intrinsic .der`), reading the
register-defined strings with `reg`. -/
def Node.IsDer (reg : Charsets.Iso2022.Register) (t : Node) : Prop :=
  NodeEncodes .der t t.encode ∧ t.intrinsic .der reg

/- RFC text (verbatim):
X.690 11.5:
  11.5      Set and sequence components with default value
  The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
  default value.

X.690 8.1:
  8.1          General rules for encoding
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

  8.1.3.6 For the indefinite form, the length octets indicate that the contents octets are terminated by end-of-contents octets
  (see 8.1.5), and shall consist of a single octet.
  8.1.3.6.1 The single octet shall have bit 8 set to one, and bits 7 to 1 set to zero.
  8.1.3.6.2 If this form of length is used, then end-of-contents octets (see 8.1.5) shall be present in the encoding following the
  contents octets.

  8.1.4      Contents octets
  The contents octets shall consist of zero, one or more octets, and shall encode the data value as specified in subsequent clauses.
      NOTE – The contents octets depend on the type of the data value; subsequent clauses follow the same sequence as the definition of
      types in ASN.1.

  8.1.5      End-of-contents octets
  The end-of-contents octets shall be present if the length is encoded as specified in 8.1.3.6, otherwise they shall not be present.
  The end-of-contents octets shall consist of two zero octets.
      NOTE – The end-of-contents octets can be considered as the encoding of a value whose tag is universal class, whose form is primitive,
      whose number of the tag is zero, and whose contents are absent, thus:

                                           End-of-contents                    Length             Contents

                                                 0016                          0016               Absent
-/
/-- One component of a SEQUENCE with `DEFAULT` under the explicit tag
`[n]` (RFC 8017 Appendix C is `DEFINITIONS EXPLICIT TAGS`, so `[n]` is a
constructed context-specific encoding wrapping the complete inner encoding).
Absent: the value is the default. Present: the inner encoding gives the value;
under DER a value equal to its default MUST be omitted (X.690 11.5), under
BER it may be present (X.690 8.1, no such rule). -/
def DefaultComp {α : Type} (r : Rules) (n : Nat) (inner : Node → α → Prop) (dflt : α)
    (part : List Node) (v : α) : Prop :=
  (part = [] ∧ v = dflt) ∨
  (∃ x, part = [.cons ⟨.contextSpecific, n⟩ [x]] ∧ inner x v ∧ (r = .der → v ≠ dflt))

end Asn1Spec

end
