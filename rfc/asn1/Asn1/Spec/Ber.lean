import Asn1.Spec.ProtoSpec
import Asn1.Spec.ProtoSpec.Tail2
import Asn1.Spec.Ber.RfcQuotes1
import Asn1.Spec.Ber.RfcQuotes2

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

/-- BER lengths, X.690 8.1.3: the short form for 0 to 127 (8.1.3.4) or the
long form with 1 to 126 subsequent octets, leading zero octets allowed, used
for any length at the sender's option (8.1.3.2 b, 8.1.3.5). The indefinite
form is in `BerNode`. -/
inductive BerLength : Nat → Bytes → Prop
  | short {n : Nat} : n < 128 → BerLength n [UInt8.ofNat n]
  | long {bs : Bytes} : 1 ≤ bs.length → bs.length ≤ 126 →
      BerLength (bigEndian bs) (UInt8.ofNat (128 + bs.length) :: bs)

mutual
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

inductive BerSeq : List Node → Bytes → Prop
  | nil : BerSeq [] []
  | cons {t : Node} {ts : List Node} {a b : Bytes} :
      BerNode t a → BerSeq ts b → BerSeq (t :: ts) (a ++ b)
end

/-- The encoding rules a party uses. -/
inductive Rules
  | der
  | ber
  deriving DecidableEq, Repr

/-- `NodeEncodes r t b`: the octets `b` are exactly one encoding of the tree
`t` under rules `r`, with nothing before or after it. DER is the encoding
`Asn1ProtoSpec` states (`Node.encode`, minimal definite lengths). -/
def NodeEncodes : Rules → Node → Bytes → Prop
  | .der, t, b => t.wf ∧ LengthsOk t ∧ t.encode = b
  | .ber, t, b => t.wf ∧ BerNode t b

/-! ## Contents of the universal types -/

/-- An INTEGER (X.690 8.3) under the tag of class `c` and number `n`;
INTEGER is always primitive (8.3.1). The rules are the same in BER and DER. -/
def IntNode (c : TagClass) (n : Nat) (t : Node) (i : Int) : Prop :=
  ∃ b, t = .prim ⟨c, n⟩ b ∧ IntegerContentOk b ∧ twosComplement b = i

/-- A universal INTEGER (tag 2). -/
def UIntNode (t : Node) (i : Int) : Prop := IntNode .universal 2 t i

/-- An OBJECT IDENTIFIER value: its arcs. -/
structure Oid where
  arcs : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- X.690 8.19.4: the first subidentifier is `(X*40) + Y`, so the first arc is
0, 1 or 2 and the second at most 39 under arcs 0 and 1. -/
def Oid.valid (o : Oid) : Prop :=
  match o.arcs with
  | x :: y :: _ => x ≤ 2 ∧ (x < 2 → y ≤ 39)
  | _ => False

/-- An OBJECT IDENTIFIER (universal 6, primitive: X.690 8.19.1) with contents
`OidContent` (8.19.2 to 8.19.4). The rules are the same in BER and DER. -/
def OidNode (t : Node) (o : Oid) : Prop :=
  o.valid ∧ ∃ c, t = .prim (Tag.univ 6) c ∧ OidContent c o.arcs

/-- The contents octets a sender writes for a valid OBJECT IDENTIFIER: the
first subidentifier `40 * X + Y`, then the others, each in base 128 with the
fewest octets and bit 8 set on all but the last (X.690 8.19.2 to 8.19.4).
These are the contents `OidContent` reads back as the same arcs. -/
def Oid.content (o : Oid) : Bytes :=
  match o.arcs with
  | x :: y :: rest =>
    markContinuation (base128 (40 * x + y)) ++ rest.flatMap (fun a => markContinuation (base128 a))
  | _ => []

/-- A NULL (universal 5, primitive, no contents octets: X.690 8.8). -/
def NullNode (t : Node) : Prop := t = .prim (Tag.univ 5) []

mutual
/-- An OCTET STRING value under the tag of class `c` and number `n`
(X.690 8.7). Primitive in both rule sets; in BER also constructed, the value
being the concatenation of the nested OCTET STRING segments (8.7.3). DER:
primitive only (10.2). -/
inductive OctetStr : Rules → TagClass → Nat → Node → Bytes → Prop
  | prim {r : Rules} {c : TagClass} {n : Nat} {b : Bytes} : OctetStr r c n (.prim ⟨c, n⟩ b) b
  | cons {r : Rules} {c : TagClass} {n : Nat} {segs : List Node} {v : Bytes} :
      r = .ber → OctetSegs segs v → OctetStr r c n (.cons ⟨c, n⟩ segs) v

inductive OctetSegs : List Node → Bytes → Prop
  | nil : OctetSegs [] []
  | cons {t : Node} {ts : List Node} {a b : Bytes} :
      OctetStr .ber .universal 4 t a → OctetSegs ts b → OctetSegs (t :: ts) (a ++ b)
end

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
/-- A BIT STRING value under the tag of class `c` and number `n` (X.690
8.6). In BER also constructed from BIT STRING segments, each but the last a
whole number of octets (8.6.4). DER: primitive only (10.2). -/
inductive BitStr : Rules → TagClass → Nat → Node → List Bool → Prop
  | prim {r : Rules} {c : TagClass} {n : Nat} {b : Bytes} {v : List Bool} :
      BitContent r b v → BitStr r c n (.prim ⟨c, n⟩ b) v
  | cons {r : Rules} {c : TagClass} {n : Nat} {segs : List Node} {v : List Bool} :
      r = .ber → BitSegs segs v → BitStr r c n (.cons ⟨c, n⟩ segs) v

inductive BitSegs : List Node → List Bool → Prop
  | nil : BitSegs [] []
  | last {t : Node} {v : List Bool} : BitStr .ber .universal 3 t v → BitSegs [t] v
  | cons {t t' : Node} {ts : List Node} {v w : List Bool} :
      BitStr .ber .universal 3 t v → v.length % 8 = 0 → BitSegs (t' :: ts) w →
      BitSegs (t :: t' :: ts) (v ++ w)
end

/-- X.690 11.6 (DER only): the encodings of the components of a SET OF value
appear in ascending order (`PaddedLe`). BER: any order (8.12.3). -/
def SetOfOrder (r : Rules) (elems : List Node) : Prop :=
  r = .der → elems.Pairwise (fun a b => PaddedLe a.encode b.encode)

/-- X.690 8.20: nonempty, minimally encoded base-128 arcs. -/
def RelativeOidContent (b : Bytes) : Prop :=
  ∃ g gs, b = (g :: gs).flatten ∧ ∀ x, x ∈ g :: gs → SubidGroup x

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

/-- X.690 8.5.6: binary REAL exponent and unsigned mantissa. Only the
long exponent form requires minimal signed contents under BER. -/
def BinaryRealParts (first : UInt8) (tail exponent mantissa : Bytes) : Prop :=
  first.toNat ≥ 128 ∧ first.toNat / 16 % 4 < 3 ∧ bigEndian mantissa > 0 ∧
  ((first.toNat % 4 < 3 ∧ exponent.length = first.toNat % 4 + 1 ∧
      tail = exponent ++ mantissa) ∨
   (first.toNat % 4 = 3 ∧ ∃ (size : UInt8),
      size.toNat ≥ 1 ∧ exponent.length = size.toNat ∧
      tail = size :: (exponent ++ mantissa) ∧ IntegerContentOk exponent))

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

/-- Signed UTC offsets. GeneralizedTime additionally permits integral-hour
offsets without the minute component. -/
def TimeOffset (wholeHours : Bool) (b : Bytes) : Prop :=
  ∃ sign hours minutes, (sign = 43 ∨ sign = 45) ∧ b = sign :: (hours ++ minutes) ∧
    TimeDigits 2 hours ∧ decimalValue hours ≤ 23 ∧
    ((TimeDigits 2 minutes ∧ decimalValue minutes ≤ 59) ∨
      (wholeHours = true ∧ minutes = []))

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

/-- UTCTime contents under the rules `r`. -/
def UtcTimeOk : Rules → Bytes → Prop
  | .der, b => ∃ t, UtcTimeContent b t
  | .ber, b => UtcTimeBer b

/-- GeneralizedTime contents under the rules `r`. -/
def GenTimeOk : Rules → Bytes → Prop
  | .der, b => ∃ t, GenTimeContent b t
  | .ber, b => GenTimeBer b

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

/-- X.680 36.5 and 44.5 leave out data-value-descriptor in these two types;
automatic tagging gives the data value tag two. -/
def EmbeddedNode (r : Rules) (t : Node) : Prop :=
  ∃ identification value b,
    t = .cons (Tag.univ t.num) [.cons ⟨.contextSpecific, 0⟩ [identification], value] ∧
    IdentificationNode identification ∧ OctetStr r .contextSpecific 2 value b

/-- X.690 10.3 and 11.6: without the type, universal 17 can be either SET
(ordered by tag, `Tag.lt`) or SET OF (ordered by encodings). These are the
two possible DER orders. -/
def UntypedSetOrder (r : Rules) (children : List Node) : Prop :=
  SetOfOrder r children ∨ (r = .der → children.Pairwise (fun a b => Tag.lt a.tag b.tag))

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

/-- `t` is a DER encoding tree (`NodeEncodes .der`: minimal definite
lengths, no UNIVERSAL 0) in which every universal value, at any depth, has
the DER contents of its type (`Node.intrinsic .der`), reading the
register-defined strings with `reg`. -/
def Node.IsDer (reg : Charsets.Iso2022.Register) (t : Node) : Prop :=
  NodeEncodes .der t t.encode ∧ t.intrinsic .der reg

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
