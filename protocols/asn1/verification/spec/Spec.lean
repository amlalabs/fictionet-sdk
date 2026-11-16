/-!
# DER for the types X.509 and private keys use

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
* `PrimDecodes` states, for each primitive type in scope, exactly which
  contents octets are valid DER and the value they denote.
* `Enc` states which tree of TLVs encodes a value of a schema. Since DER
  allows no alternative encodings (X.690 7.4, with no exception), this is
  also what an encoder must produce. For TeletexString, X.690 11.4 fixes the
  escape sequences and shifts (`teletexDerCoding`).
  `Decodes` turns it into bytes. An absent DEFAULT component decodes to its
  default value, and a component whose value is its default is left out.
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
  TeletexString among them, and is stated in `teletexDerCoding`.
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
* Two cells of registration 165 (TeletexString). The register entry says the
  set has 8446 characters, 128 of them half-width (its 1.10). Its published
  scan cuts off the last column of every chart section (columns 19, 38, 57
  and 76), and the visible cells plus the counts the entry states fix all but
  two cells, which must lie among row 11 columns 38, 57 and 76. Which two is
  not recoverable from the register as published, so `ir165Rows` lists the
  8444 cells that are fixed and leaves those three out. This is an open item:
  it needs a legible copy of the register's 165 chart.

## Sources besides X.690 and X.680

* The ISO International Register of Coded Character Sets to be used with
  Escape Sequences (ISO-IR), entries 6, 87, 102, 103, 106, 107, 126, 144,
  150, 153, 156, 164, 165 and 168: the sets that define TeletexString
  (X.680 41 Table 8). Each entry gives the set's escape sequences and its code
  table; positions marked "shall not be used" are not characters.
* ECMA-35 6th edition (= ISO/IEC 2022:1994): the 8-bit code structure that
  X.690 8.23.5 refers to (designation, locking and single shifts, 8.1 to 8.5).
* ECMA-48 5th edition (= ISO/IEC 6429:1992): control sequence syntax (5.4)
  and the final bytes it allocates (Tables 3 and 4).
* CCITT Rec. T.61 (11/88), which ISO-IR 103 note 3 refers to for the
  diacritical mark combinations (4.1.3.1 and Annex B, Figure B-1).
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
      if rest.length < k then .error .truncated
      else
        let ds := rest.take k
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
      if r2.length < len then .error .truncated
      else .ok (⟨t, cons, len⟩, r2.take len, r2.drop len)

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
    identifierOctets t true ++ lengthOctets (Node.encodeAll cs).length ++ Node.encodeAll cs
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

/-- One character of a TeletexString value. X.680 41 Table 8 defines the type
by registrations of the ISO International Register; a character is a cell of
one of their code tables (X.680 43.2: a character corresponds to a cell,
control or graphic, combining or not). The ISO/IEC 2022 code extension
functions (designating escape sequences, LS0, LS1, SS2, SS3) select tables
and are not characters. -/
inductive TeletexElem where
  /-- SPACE, 2/0 while a 94 or 94×94 set is in GL (X.680 Table 8 "+ SPACE";
  ECMA-35 8.3.1). -/
  | space
  /-- DELETE, 7/15 while a 94 or 94×94 set is in GL (X.680 Table 8
  "+ DELETE"; ECMA-35 8.3.1). -/
  | delete
  /-- A graphic character: the registration of its set and its cell, as one
  column/row value 0x20 to 0x7F per byte (one for a 94 or 96 set, two for a
  94×94 set: row then cell, each 0x21 to 0x7E). -/
  | graphic (reg : Nat) (cell : List Nat)
  /-- A control function that is a cell of registration 106 (C0, the octet
  value) or 107 (C1, the octet value 0x80 to 0x9F). -/
  | control (reg : Nat) (cell : Nat)
  /-- A control sequence introduced by CSI of registration 107: parameter
  bytes, intermediate bytes and the final byte (ECMA-48 5.4). -/
  | controlSequence (params : List Nat) (intermediates : List Nat) (final : Nat)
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
  | teletex (chars : List TeletexElem)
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
  | enumerated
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
  /-- ANY, ANY DEFINED BY, or an open type field: any one complete
  encoding (X.690 8.15). -/
  | openType
  /-- SEQUENCE; `extensible` is true when the type has an extension marker
  after the listed components (X.680 25). -/
  | sequence (fields : List (Schema × Presence)) (extensible : Bool)
  | sequenceOf (item : Schema) (size : SizeRange)
  | set (fields : List (Schema × Presence))
  | setOf (item : Schema) (size : SizeRange)
  | choice (alternatives : List Schema)
  | tagged (tag : Tag) (mode : TagMode) (inner : Schema)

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
  | .enumerated => some .enumerated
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

/-- ISO/IEC 10646 scalar values: code points up to 10FFFF, surrogates
excluded (ISO/IEC 10646 clause 9 code space; Annex D for UTF-8). -/
def IsScalar (ch : Nat) : Prop := ch ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ ch ∧ ch ≤ 0xDFFF)

/-- The UTF-8 octets of a scalar value in the smallest number of octets
(X.690 8.23.10; ISO/IEC 10646 Annex D, the same form as RFC 3629 3). -/
def utf8Encode (ch : Nat) : List Nat :=
  if ch < 0x80 then [ch]
  else if ch < 0x800 then [0xC0 + ch / 64, 0x80 + ch % 64]
  else if ch < 0x10000 then [0xE0 + ch / 4096, 0x80 + ch / 64 % 64, 0x80 + ch % 64]
  else [0xF0 + ch / 262144, 0x80 + ch / 4096 % 64, 0x80 + ch / 64 % 64, 0x80 + ch % 64]

/-- Characters X.690 8.23.9 a) to c) and f) forbid in BMPString and
UniversalString: ESCAPE, which introduces every ISO/IEC 2022 announcer,
designating, identifying and invoking escape sequence, and the invoking
control functions SHIFT OUT (LS1), SHIFT IN (LS0), SINGLE SHIFT TWO and
SINGLE SHIFT THREE. -/
def iso2022Controls : List Nat := [0x0E, 0x0F, 0x1B, 0x8E, 0x8F]

/-- X.690 8.23.9 e): no control sequence identifying a subset of graphic
characters (ISO/IEC 10646 16.3, IDENTIFY UNIVERSAL CHARACTER SUBSET). It is an
ISO/IEC 6429 control sequence: CSI (U+009B; the 7-bit form ESC [ is already
excluded since ESCAPE is), parameter characters U+0030 to U+003F, the single
intermediate SPACE U+0020, and a final byte that ISO/IEC 6429 reserves for
ISO/IEC 10646. ECMA-48 5th edition Table 4 leaves both 06/13 and 06/14
unallocated after the intermediate 02/00, and sources differ on which one
IUCS uses. Both are excluded: one is IUCS (8.23.9 e)), and the other is no
control function of ISO/IEC 6429 (ECMA-48 5.4: unallocated combinations
"shall not be used"; 8.23.9 permits only ISO/IEC 6429 control functions). -/
def NoSubsetIdentification (chars : List Nat) : Prop :=
  ¬ ∃ pre params f post,
    chars = pre ++ [0x9B] ++ params ++ [0x20, f] ++ post ∧
    (∀ p, p ∈ params → 0x30 ≤ p ∧ p ≤ 0x3F) ∧ (f = 0x6D ∨ f = 0x6E)

/-- PrintableString characters (X.680 41.4 Table 10). -/
def IsPrintable (ch : Nat) : Prop :=
  (0x41 ≤ ch ∧ ch ≤ 0x5A) ∨ (0x61 ≤ ch ∧ ch ≤ 0x7A) ∨ (0x30 ≤ ch ∧ ch ≤ 0x39) ∨
  ch ∈ [0x20, 0x27, 0x28, 0x29, 0x2B, 0x2C, 0x2D, 0x2E, 0x2F, 0x3A, 0x3D, 0x3F]

/-- Contents of each restricted string type and the characters they carry.
All are primitive in DER (X.690 10.2). -/
def StringContent : StringKind → Bytes → List Nat → Prop
  -- X.690 8.23.10: ISO/IEC 10646 Annex D in the fewest octets, with no
  -- announcers or escape sequences.
  | .utf8, c, chars =>
    c.map UInt8.toNat = chars.flatMap utf8Encode ∧
    ∀ ch, ch ∈ chars → IsScalar ch ∧ ch ≠ 0x1B
  -- X.680 41.2 Table 9: digits and SPACE; X.690 8.23.4: coded as in
  -- VisibleString; Table 3: no escape sequences.
  | .numeric, c, chars =>
    chars = c.map UInt8.toNat ∧ ∀ ch, ch ∈ chars → (0x30 ≤ ch ∧ ch ≤ 0x39) ∨ ch = 0x20
  -- X.680 41.4 Table 10; X.690 8.23.4; Table 3: no escape sequences.
  | .printable, c, chars =>
    chars = c.map UInt8.toNat ∧ ∀ ch, ch ∈ chars → IsPrintable ch
  -- TeletexString values are not lists of numbers; see `TeletexContent`.
  | .teletex, _, _ => False
  -- X.680 41 Table 8: registrations 1 and 6, SPACE and DELETE, so 00 to 7F;
  -- X.690 Table 3: explicit escape sequences not allowed, so no ESCAPE.
  | .ia5, c, chars =>
    chars = c.map UInt8.toNat ∧ ∀ ch, ch ∈ chars → ch < 0x80 ∧ ch ≠ 0x1B
  -- X.680 41 Table 8: registration 6 and SPACE, so 20 to 7E; Table 3.
  | .visible, c, chars =>
    chars = c.map UInt8.toNat ∧ ∀ ch, ch ∈ chars → 0x20 ≤ ch ∧ ch ≤ 0x7E
  -- X.690 8.23.7: four-octet canonical form, no signature (no leading
  -- FEFF), 8.23.9.
  | .universal, c, chars =>
    c.map UInt8.toNat =
      chars.flatMap (fun ch => [ch / 16777216, ch / 65536 % 256, ch / 256 % 256, ch % 256]) ∧
    (∀ ch, ch ∈ chars → IsScalar ch ∧ ch ∉ iso2022Controls) ∧
    chars.head? ≠ some 0xFEFF ∧ NoSubsetIdentification chars
  -- X.690 8.23.8: two-octet BMP form, no signature, 8.23.9.
  | .bmp, c, chars =>
    c.map UInt8.toNat = chars.flatMap (fun ch => [ch / 256, ch % 256]) ∧
    (∀ ch, ch ∈ chars → ch < 0x10000 ∧ IsScalar ch ∧ ch ∉ iso2022Controls) ∧
    chars.head? ≠ some 0xFEFF ∧ NoSubsetIdentification chars

/-! ## TeletexString contents (X.690 8.23.5)

X.690 8.23.5: the octets ISO/IEC 2022 specifies for an 8-bit environment,
using the escape sequences and codings of the registrations that define the
type. X.680 41 Table 8 lists them: 6, 87, 102, 103, 106, 107, 126, 144, 150,
153, 156, 164, 165, 168, SPACE and DELETE.
* 8.23.5.1: an escape sequence is used only if one of those registrations
  specifies it. That admits the designations in `teletexDesignations` and
  `teletexControlDesignations` and no other escape sequence: no announcer
  (also 8.23.5.4), and none of the escape-sequence shift functions LS2, LS3,
  LS1R, LS2R, LS3R or the ESC Fe form of C1 controls, since no registration
  of Table 8 specifies them. Nothing is ever invoked in GR, so octets 10/0 to
  15/15 occur only after a single shift with GR as the single-shift area.
* 8.23.5.2 and Table 3: every string starts with registration 102 as G0
  invoked in GL (ESC 2/8 7/5 LS0), 106 as C0 (ESC 2/1 4/5) and 107 as C1
  (ESC 2/2 4/8). G1, G2 and G3 start undesignated.
* 8.23.5.3 and Table 3: explicit escape sequences are allowed, at any point.
The code structure is ECMA-35 clause 8: LS0 and LS1 invoke G0 or G1 in GL
(8.3.1), SS2 and SS3 take one character from G2 or G3 (8.4), C0 is in CL
(8.5.1) and C1 in CR (8.5.2: 107 is designated by its ESC 2/2 F sequence, and
its ESC Fe form is not an escape sequence any registration specifies).
ECMA-35 8.4 leaves the choice of the single-shift area, GL or GR, to the
specification of the code version, and X.690 does not make it; `teletexParse`
reads either.

That is the coding the basic encoding rules allow, with many codings of one
value (X.690 7.3 and the Table 3 NOTE). DER allows exactly one (X.690 7.4),
and X.690 11.4 fixes it: an escape sequence designates a register entry only
when the entry of the character is not designated as G0, G1, G2, G3, C0 or
C1, and every designation and invocation is into the smallest numbered G or
C set for which the entry has an escape sequence (NOTE 1: G0, G1, G2, G3; C0,
C1). `teletexDerCoding` states the one coding this leaves. -/

/-- Set sizes (ECMA-35 6.3). -/
inductive SetSize where
  | s94
  | s96
  | s94x94
  deriving DecidableEq, Repr

/-- `n` lies in the closed range from `a` to `b`. -/
def inRange (a b n : Nat) : Bool := a ≤ n && n ≤ b

/-- The cells of a 94×94 set, by rows: first row, last row, and the ranges of
cell numbers (1 to 94) that are characters in each of those rows. -/
abbrev RowTable := List (Nat × Nat × List (Nat × Nat))

def RowTable.has (t : RowTable) (row cell : Nat) : Bool :=
  t.any (fun (r1, r2, cs) => inRange r1 r2 row && cs.any (fun (a, b) => inRange a b cell))

/-- ISO-IR 168 (JIS X 0208-1990), 6879 characters. -/
def jis168Rows : RowTable :=
  [ (1, 1, [(1, 94)]),
    (2, 2, [(1, 14), (26, 33), (42, 48), (60, 74), (82, 89), (94, 94)]),
    (3, 3, [(16, 25), (33, 58), (65, 90)]),
    (4, 4, [(1, 83)]),
    (5, 5, [(1, 86)]),
    (6, 6, [(1, 24), (33, 56)]),
    (7, 7, [(1, 33), (49, 81)]),
    (8, 8, [(1, 32)]),
    (16, 46, [(1, 94)]),
    (47, 47, [(1, 51)]),
    (48, 83, [(1, 94)]),
    (84, 84, [(1, 6)]) ]

/-- ISO-IR 87 (JIS C 6226-1983), 6877 characters: ISO-IR 168 without 84/05
and 84/06, which 168 adds (its description). -/
def jis87Rows : RowTable :=
  [ (1, 1, [(1, 94)]),
    (2, 2, [(1, 14), (26, 33), (42, 48), (60, 74), (82, 89), (94, 94)]),
    (3, 3, [(16, 25), (33, 58), (65, 90)]),
    (4, 4, [(1, 83)]),
    (5, 5, [(1, 86)]),
    (6, 6, [(1, 24), (33, 56)]),
    (7, 7, [(1, 33), (49, 81)]),
    (8, 8, [(1, 32)]),
    (16, 46, [(1, 94)]),
    (47, 47, [(1, 51)]),
    (48, 83, [(1, 94)]),
    (84, 84, [(1, 4)]) ]

/-- ISO-IR 165 (GB 2312 with GB 6345.1 and GB 8565.2): the 8444 cells fixed
by its code table and stated counts (see "Left out" in the header for the
other two). Row 6 adds Greek final sigma at 6/57 and 22 background
characters at 6/60 to 6/81; row 8 has the six special syllable characters
8/27 to 8/32; rows 10 and 11 are the half-width characters; rows 12 to 15
and 90 to 94 are the added Chinese characters (row 14 ends at 92); rows 88
and 89 are empty (its 1.12). -/
def ir165Rows : RowTable :=
  [ (1, 1, [(1, 94)]),
    (2, 2, [(17, 66), (69, 78), (81, 92)]),
    (3, 3, [(1, 94)]),
    (4, 4, [(1, 83)]),
    (5, 5, [(1, 86)]),
    (6, 6, [(1, 24), (33, 57), (60, 81)]),
    (7, 7, [(1, 33), (49, 81)]),
    (8, 8, [(1, 32), (37, 73)]),
    (9, 9, [(4, 79)]),
    (10, 10, [(1, 94)]),
    (11, 11, [(1, 32)]),
    (12, 13, [(1, 94)]),
    (14, 14, [(1, 92)]),
    (15, 54, [(1, 94)]),
    (55, 55, [(1, 89)]),
    (56, 87, [(1, 94)]),
    (90, 94, [(1, 94)]) ]

/-- The size of each graphic set of X.680 Table 8 for TeletexString (the TYPE
of each ISO-IR entry). -/
def teletexGraphicSet : Nat → Option SetSize
  | 6 => some .s94
  | 102 => some .s94
  | 103 => some .s94
  | 150 => some .s94
  | 126 => some .s96
  | 144 => some .s96
  | 153 => some .s96
  | 156 => some .s96
  | 164 => some .s96
  | 87 => some .s94x94
  | 165 => some .s94x94
  | 168 => some .s94x94
  | _ => none

/-- A 94×94 cell: two octet values 0x21 to 0x7E, row and cell 1 to 94. -/
def cell94x94 (t : RowTable) (r c : Nat) : Bool :=
  inRange 0x21 0x7E r && inRange 0x21 0x7E c && t.has (r - 0x20) (c - 0x20)

/-- The cells that are characters, from each ISO-IR entry's code table:
cells marked "This position shall not be used" (crossed in the table) are
not characters. Cells are column/row values; a 94 set uses 2/1 to 7/14, a 96
set 2/0 to 7/15. -/
def teletexCellAssigned : Nat → List Nat → Bool
  -- ISO-IR 6 (ASCII graphics): all 94.
  | 6, [p] => inRange 0x21 0x7E p
  -- ISO-IR 102 (T.61 primary set), 88: not 5/12, 5/14, 6/0, 7/11, 7/13, 7/14.
  | 102, [p] => inRange 0x21 0x7E p && !([0x5C, 0x5E, 0x60, 0x7B, 0x7D, 0x7E].contains p)
  -- ISO-IR 103 (T.61 supplementary set), 67: not 2/9, 2/10, 2/12 to 2/15,
  -- 3/9, 3/10, 4/0, 4/9, column 5, 6/5.
  | 103, [p] =>
    inRange 0x21 0x7E p && !inRange 0x50 0x5F p &&
      !([0x29, 0x2A, 0x2C, 0x2D, 0x2E, 0x2F, 0x39, 0x3A, 0x40, 0x49, 0x65].contains p)
  -- ISO-IR 150 (Greek primary set): not 5/2, 5/10, 6/0, 7/10.
  | 150, [p] => inRange 0x21 0x7E p && !([0x52, 0x5A, 0x60, 0x7A].contains p)
  -- ISO-IR 126 (Latin/Greek right-hand part), 90: not 2/4, 2/5, 2/10, 2/14,
  -- 5/2, 7/15.
  | 126, [p] => inRange 0x20 0x7F p && !([0x24, 0x25, 0x2A, 0x2E, 0x52, 0x7F].contains p)
  -- ISO-IR 144 (Latin/Cyrillic right-hand part): every cell of its table and
  -- listing names a character.
  | 144, [p] => inRange 0x20 0x7F p
  -- ISO-IR 153 (basic Cyrillic), 68: 2/0, 2/1, 2/13, columns 3 to 6, 7/1.
  | 153, [p] => p == 0x20 || p == 0x21 || p == 0x2D || inRange 0x30 0x6F p || p == 0x71
  -- ISO-IR 156 (ISO/IEC 6937 supplementary set): not 2/4, 2/6, 4/0, 4/9,
  -- 4/12, 5/8 to 5/11, 6/5 (its listing; the entry's description says 87
  -- characters, while its table and listing name 86).
  | 156, [p] =>
    inRange 0x20 0x7F p && !inRange 0x58 0x5B p &&
      !([0x24, 0x26, 0x40, 0x49, 0x4C, 0x65].contains p)
  -- ISO-IR 164 (Hebrew supplementary set), 27: 6/0 to 7/10.
  | 164, [p] => inRange 0x60 0x7A p
  | 87, [r, c] => cell94x94 jis87Rows r c
  | 165, [r, c] => cell94x94 ir165Rows r c
  | 168, [r, c] => cell94x94 jis168Rows r c
  | _, _ => false

/-- The designating escape sequences of the graphic sets, as the octets after
ESC, with the element they designate (0 to 3 for G0 to G3) and the
registration, exactly as each ISO-IR entry lists them. -/
def teletexDesignations : List (List Nat × Nat × Nat) :=
  [ ([0x28, 0x42], 0, 6), ([0x29, 0x42], 1, 6),
    ([0x24, 0x42], 0, 87), ([0x24, 0x29, 0x42], 1, 87),
    ([0x24, 0x2A, 0x42], 2, 87), ([0x24, 0x2B, 0x42], 3, 87),
    ([0x28, 0x75], 0, 102), ([0x29, 0x75], 1, 102), ([0x2A, 0x75], 2, 102), ([0x2B, 0x75], 3, 102),
    ([0x28, 0x76], 0, 103), ([0x29, 0x76], 1, 103), ([0x2A, 0x76], 2, 103), ([0x2B, 0x76], 3, 103),
    ([0x2D, 0x46], 1, 126), ([0x2E, 0x46], 2, 126), ([0x2F, 0x46], 3, 126),
    ([0x2D, 0x4C], 1, 144), ([0x2E, 0x4C], 2, 144), ([0x2F, 0x4C], 3, 144),
    ([0x28, 0x21, 0x40], 0, 150), ([0x29, 0x21, 0x40], 1, 150),
    ([0x2A, 0x21, 0x40], 2, 150), ([0x2B, 0x21, 0x40], 3, 150),
    ([0x2D, 0x4F], 1, 153), ([0x2E, 0x4F], 2, 153), ([0x2F, 0x4F], 3, 153),
    ([0x2D, 0x52], 1, 156), ([0x2E, 0x52], 2, 156), ([0x2F, 0x52], 3, 156),
    ([0x2D, 0x53], 1, 164), ([0x2E, 0x53], 2, 164), ([0x2F, 0x53], 3, 164),
    ([0x24, 0x28, 0x45], 0, 165), ([0x24, 0x29, 0x45], 1, 165),
    ([0x24, 0x2A, 0x45], 2, 165), ([0x24, 0x2B, 0x45], 3, 165),
    ([0x26, 0x40, 0x1B, 0x24, 0x42], 0, 168), ([0x26, 0x40, 0x1B, 0x24, 0x29, 0x42], 1, 168),
    ([0x26, 0x40, 0x1B, 0x24, 0x2A, 0x42], 2, 168), ([0x26, 0x40, 0x1B, 0x24, 0x2B, 0x42], 3, 168) ]

/-- The control set designations, ESC 2/1 4/5 (106 as C0) and ESC 2/2 4/8
(107 as C1). They are the only control sets of X.680 Table 8, so these
designate again the sets already in place, and X.690 11.4 keeps them out of
every DER coding (`teletexDerCoding` never emits them). -/
def teletexControlDesignations : List (List Nat) := [[0x21, 0x45], [0x22, 0x48]]

/-- The single-shift area (ECMA-35 8.4). -/
inductive SsArea where
  | gl
  | gr
  deriving DecidableEq, Repr

/-- The cell an octet in the single-shift area denotes for a set of size
`sz` (ECMA-35 8.4: 2/1 to 7/14 or 10/1 to 15/14 for 94 and 94×94 sets, 2/0
to 7/15 or 10/0 to 15/15 for 96 sets). -/
def ssCell (area : SsArea) (sz : SetSize) (b : Nat) : Option Nat :=
  let lo := if sz == .s96 then 0x20 else 0x21
  let hi := if sz == .s96 then 0x7F else 0x7E
  match area with
  | .gl => if inRange lo hi b then some b else none
  | .gr => if inRange (lo + 0x80) (hi + 0x80) b then some (b - 0x80) else none

/-- The code state while reading: the registrations designated as G0 to G3,
and the element invoked in GL (0 or 1; LS0 and LS1 are the only locking
shifts of registration 106). -/
structure TeletexState where
  g : List (Option Nat)
  gl : Nat

/-- X.690 8.23.5.2, Table 3: 102 as G0, invoked in GL. -/
def TeletexState.initial : TeletexState := ⟨[some 102, none, none, none], 0⟩

/-- The registration and size of the set designated as element `i`. -/
def TeletexState.set? (st : TeletexState) (i : Nat) : Option (Nat × SetSize) :=
  match st.g[i]? with
  | some (some r) => (teletexGraphicSet r).map (fun sz => (r, sz))
  | _ => none

/-- Read TeletexString octets into characters, or `none` when they are not a
valid coding. `fuel` bounds the steps; every step reads at least one octet,
so `bs.length + 1` is always enough.
* CL: the cells of registration 106 (BS 0/8, LF 0/10, FF 0/12, CR 0/13,
  LS1 0/14, LS0 0/15, SS2 1/9, SUB 1/10, ESC 1/11, SS3 1/13); every other CL
  octet is a cell 106 does not have.
* CR: the cells of registration 107 (PLD 8/11, PLU 8/12, CSI 9/11). CSI
  starts a control sequence (ECMA-48 5.4): parameter bytes 3/0 to 3/15,
  intermediate bytes 2/0 to 2/15, final byte 4/0 to 7/14.
* ESC starts one of the designations the registrations specify.
* GL: the set invoked there. With a 94 or 94×94 set, 2/0 is SPACE and 7/15
  is DELETE (ECMA-35 8.3.1); a 94×94 character takes two octets.
* GR: only after SS2 or SS3 when GR is the single-shift area. -/
def teletexParse (area : SsArea) : Nat → TeletexState → List Nat → Option (List TeletexElem)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel + 1, st, b :: rest =>
    if [0x08, 0x0A, 0x0C, 0x0D, 0x1A].contains b then
      (teletexParse area fuel st rest).map (.control 106 b :: ·)
    else if b == 0x0E then teletexParse area fuel { st with gl := 1 } rest
    else if b == 0x0F then teletexParse area fuel { st with gl := 0 } rest
    else if b == 0x19 || b == 0x1D then
      match st.set? (if b == 0x19 then 2 else 3) with
      | none => none
      | some (r, sz) =>
        let n := if sz == .s94x94 then 2 else 1
        let cells := (rest.take n).filterMap (ssCell area sz)
        if cells.length == n && teletexCellAssigned r cells then
          (teletexParse area fuel st (rest.drop n)).map (.graphic r cells :: ·)
        else none
    else if b == 0x1B then
      match teletexDesignations.find? (fun (s, _, _) => rest.take s.length == s) with
      | some (s, i, r) => teletexParse area fuel { st with g := st.g.set i (some r) } (rest.drop s.length)
      | none =>
        match teletexControlDesignations.find? (fun s => rest.take s.length == s) with
        | some s => teletexParse area fuel st (rest.drop s.length)
        | none => none
    else if b == 0x8B || b == 0x8C then
      (teletexParse area fuel st rest).map (.control 107 b :: ·)
    else if b == 0x9B then
      let ps := rest.takeWhile (inRange 0x30 0x3F)
      let r1 := rest.drop ps.length
      let is := r1.takeWhile (inRange 0x20 0x2F)
      match r1.drop is.length with
      | f :: r2 =>
        if inRange 0x40 0x7E f then
          (teletexParse area fuel st r2).map (.controlSequence ps is f :: ·)
        else none
      | [] => none
    else if inRange 0x20 0x7F b then
      match st.set? st.gl with
      | none => none
      | some (r, sz) =>
        if sz != .s96 && b == 0x20 then (teletexParse area fuel st rest).map (.space :: ·)
        else if sz != .s96 && b == 0x7F then (teletexParse area fuel st rest).map (.delete :: ·)
        else if sz != .s94x94 then
          if teletexCellAssigned r [b] then
            (teletexParse area fuel st rest).map (.graphic r [b] :: ·)
          else none
        else
          match rest with
          | b2 :: r2 =>
            if teletexCellAssigned r [b, b2] then
              (teletexParse area fuel st r2).map (.graphic r [b, b2] :: ·)
            else none
          | [] => none
    else none

/-- The combinations of diacritical marks (ISO-IR 103 cells) and basic Latin
letters that T.61 defines (Annex B, Figure B-1): each mark with the letters
it takes in both cases, and the letters it takes in one case only (small g
with acute, capital I with dot above, capital G with cedilla). -/
def t61Combinations : List (Nat × String × List Nat) :=
  [ (0x41, "aeiou", []),              -- grave accent
    (0x42, "aceilnorsuyz", [0x67]),   -- acute accent
    (0x43, "aceghijosuwy", []),       -- circumflex accent
    (0x44, "ainou", []),              -- tilde
    (0x45, "aeiou", []),              -- macron
    (0x46, "agu", []),                -- breve
    (0x47, "cegz", [0x49]),           -- dot above
    (0x48, "aeiouy", []),             -- diaeresis or umlaut mark
    (0x4A, "au", []),                 -- ring
    (0x4B, "cklnrst", [0x47]),        -- cedilla
    (0x4D, "ou", []),                 -- double acute accent
    (0x4E, "aeiu", []),               -- ogonek
    (0x4F, "cdelnrstz", []) ]         -- caron

/-- Diacritical mark `d` combines with the letter at cell `l`. -/
def t61Combines (d l : Nat) : Bool :=
  t61Combinations.any (fun (d', both, single) =>
    d' == d &&
      (let small := both.toList.map Char.toNat
       small.contains l || (inRange 0x41 0x5A l && small.contains (l + 0x20)) || single.contains l))

/-- The ISO-IR 103 cells that are non-spacing diacritical marks (its note 3:
4/1 to 4/8, 4/10, 4/11, 4/13 to 4/15). -/
def t61Diacritic (p : Nat) : Bool :=
  inRange 0x41 0x48 p || p == 0x4A || p == 0x4B || inRange 0x4D 0x4F p

def TeletexElem.isControl : TeletexElem → Bool
  | .control _ _ => true
  | .controlSequence _ _ _ => true
  | _ => false

/-- ISO-IR 103 notes 3 and 4, with T.61 4.1.3.1:
* a diacritical mark is used only with SPACE (b) and d)) or with a basic
  Latin letter it combines with (Annex B), which comes next; the letter is a
  primary set character, so of registration 102 or, by X.680 Table 8 Note 2,
  of registration 6;
* the non-spacing underline 4/12 is never used alone: a graphic character
  or SPACE follows it, possibly after control functions (e)).
Code extension functions (designations and shifts) are not characters and
may come between. -/
def T61Combining : List TeletexElem → Prop
  | [] => True
  | .graphic 103 [p] :: rest =>
    (t61Diacritic p = true →
      rest.head? = some .space ∨
      ∃ r l tl, rest = .graphic r [l] :: tl ∧ (r = 6 ∨ r = 102) ∧ t61Combines p l = true) ∧
    (p = 0x4C →
      (rest.dropWhile TeletexElem.isControl).head? = some .space ∨
      ∃ r cs tl, rest.dropWhile TeletexElem.isControl = .graphic r cs :: tl) ∧
    T61Combining rest
  | _ :: rest => T61Combining rest

/-! ### The DER coding of a TeletexString (X.690 11.4, 7.4)

X.690 11.4 NOTE 2: each character is associated with one register entry, so
a value (`TeletexElem` list) names the entry of every graphic character, and
11.4 then leaves one coding:
* A character whose entry is designated as some G element is coded with no
  escape sequence. If that element is not in GL it is invoked (LS0 0/15 for
  G0, LS1 0/14 for G1, ECMA-35 8.3.1).
* A character whose entry is not designated is preceded by the entry's
  escape sequence for the smallest numbered G element it has one for, then
  by the locking shift that invokes that element, if it is not in GL. The
  designation comes before the shift, as in the assumed sequences of Table 3
  (ESC 2/8 7/5 LS0).
Every entry of X.680 Table 8 has a G0 or a G1 sequence (the 94 and 94×94
sets G0, the 96 sets G1), so G2 and G3 are never designated and no single
shift occurs. 106 and 107 are C0 and C1 from the start and no other control
set is allowed, so no control set designation occurs. X.690 7.4 allows no
alternative encoding, so nothing else occurs either: no escape sequence or
shift a character does not need, none at the end, and no shift that invokes
the element already in GL. -/

/-- The element (0 to 3) where registration `r` is designated, if any. -/
def TeletexState.find? (st : TeletexState) (r : Nat) : Option Nat :=
  [0, 1, 2, 3].find? (fun i => st.g[i]? == some (some r))

/-- X.690 11.4: the escape sequence (octets after ESC) that designates
registration `r` into the smallest numbered G element for which its entry
has one, and that element. -/
def teletexLowestDesignation (r : Nat) : Option (List Nat × Nat) :=
  [0, 1, 2, 3].findSome? (fun i =>
    (teletexDesignations.find? (fun (_, j, r') => j == i && r' == r)).map (fun (s, _, _) => (s, i)))

/-- Invoke element `i` in GL: nothing when it is there already, else LS0
(0/15) for G0 or LS1 (0/14) for G1 (ECMA-35 8.3.1; the only locking shifts of
registration 106). -/
def TeletexState.invoke (st : TeletexState) (i : Nat) : Option (List Nat × TeletexState) :=
  if st.gl == i then some ([], st)
  else if i == 0 then some ([0x0F], { st with gl := 0 })
  else if i == 1 then some ([0x0E], { st with gl := 1 })
  else none

/-- SPACE 2/0 or DELETE 7/15 (`b`): coded in GL while a 94 or 94×94 set is
there (ECMA-35 8.3.1). While a 96 set is in GL, where 2/0 and 7/15 are its
own characters, G0 (always a 94 or 94×94 set) is invoked first. -/
def teletexSpaceDelete (st : TeletexState) (b : Nat) : Option (List Nat × TeletexState) :=
  match st.set? st.gl with
  | some (_, sz) =>
    if sz != .s96 then some ([b], st)
    else (st.invoke 0).map (fun (pre, st') => (pre ++ [b], st'))
  | none => none

/-- The DER octets for one element in state `st`, and the state after. -/
def teletexDerStep (st : TeletexState) : TeletexElem → Option (List Nat × TeletexState)
  | .space => teletexSpaceDelete st 0x20
  | .delete => teletexSpaceDelete st 0x7F
  | .graphic r cells =>
    match st.find? r with
    | some i => (st.invoke i).map (fun (pre, st') => (pre ++ cells, st'))
    | none =>
      match teletexLowestDesignation r with
      | none => none
      | some (s, i) =>
        let st1 : TeletexState := { st with g := st.g.set i (some r) }
        (st1.invoke i).map (fun (pre, st') => (0x1B :: s ++ pre ++ cells, st'))
  -- 106 is C0 and 107 is C1 throughout: the control is its own octet.
  | .control r b => if r == 106 || r == 107 then some ([b], st) else none
  -- CSI 9/11, then the sequence (ECMA-48 5.4).
  | .controlSequence ps is f => some (0x9B :: ps ++ is ++ [f], st)

/-- The one DER coding of the elements `es` from state `st` (X.690 11.4,
7.4). -/
def teletexDerCoding : TeletexState → List TeletexElem → Option (List Nat)
  | _, [] => some []
  | st, e :: rest =>
    match teletexDerStep st e with
    | none => none
    | some (out, st') => (teletexDerCoding st' rest).map (out ++ ·)

/-- TeletexString contents `c` code the characters `chars` in DER:
* they read as a valid coding of `chars` from the initial state of Table 3
  (X.690 8.23.5). The DER coding has no single shift, so the single-shift
  area plays no part; GL is used;
* `chars` meet the T.61 combination rules of ISO-IR 103. The non-spacing
  marks of ISO-IR 156 carry no combination rule: its entry states none;
* `c` is exactly the coding X.690 11.4 and 7.4 leave (`teletexDerCoding`).
-/
def TeletexContent (c : Bytes) (chars : List TeletexElem) : Prop :=
  teletexParse .gl (c.length + 1) TeletexState.initial (c.map UInt8.toNat) = some chars ∧
    T61Combining chars ∧
    teletexDerCoding TeletexState.initial chars = some (c.map UInt8.toNat)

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
ISO 8601 4.2.1 permits and which ITU-R TF.460-6 places at 23:59:60 UTC. -/
def GenTimeContent (c : Bytes) (t : GenTime) : Prop :=
  c.map UInt8.toNat =
    digits4 t.year ++ digits2 t.month ++ digits2 t.day ++
    digits2 t.hour ++ digits2 t.minute ++ digits2 t.second ++
    (if t.fraction = [] then [] else 0x2E :: t.fraction.map (· + 0x30)) ++ [0x5A] ∧
  t.year < 10000 ∧ ValidDate t.year t.month t.day ∧
  t.hour < 24 ∧ t.minute < 60 ∧
  (t.second < 60 ∨ (t.second = 60 ∧ t.hour = 23 ∧ t.minute = 59)) ∧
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
`Enc.namedBits`. -/
def Schema.SizeOk : Schema → Value → Prop
  | .bitString _ sz, .bitString bits => sz.Contains bits.length
  | .octetString sz, .octetString o => sz.Contains o.length
  | .string .teletex sz, .teletex chars => sz.Contains chars.length
  | .string _ sz, .string _ chars => sz.Contains chars.length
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
  | openType {t : Tag} : HasTag .openType t
  | sequence {fs : List (Schema × Presence)} {ext : Bool} : HasTag (.sequence fs ext) (Tag.univ 16)
  | sequenceOf {s : Schema} {sz : SizeRange} : HasTag (.sequenceOf s sz) (Tag.univ 16)
  | set {fs : List (Schema × Presence)} : HasTag (.set fs) (Tag.univ 17)
  | setOf {s : Schema} {sz : SizeRange} : HasTag (.setOf s sz) (Tag.univ 17)
  | choice {alts : List Schema} {a : Schema} {t : Tag} :
      a ∈ alts → HasTag a t → HasTag (.choice alts) t
  | tagged {t : Tag} {m : TagMode} {s : Schema} : HasTag (.tagged t m s) t

/-- Two schemas share no outermost tag. -/
def TagsDisjoint (a b : Schema) : Prop := ∀ t, HasTag a t → ¬ HasTag b t

/-! ## Open types

An open type holds one complete encoding of a value of some type
(X.690 8.15), and under DER that encoding meets clauses 10 and 11 as well. The
bytes alone do not say which type; an encoding is valid when some type in
scope makes it valid DER. For universal tags in scope that means the content
rules of the type; for universal SET (tag 17), whose components may be a SET
or a SET OF, one of the two orders; for other classes, an implicitly tagged
OCTET STRING or SEQUENCE accepts any primitive contents or any list of valid
encodings. A universal tag of a type left out of scope is rejected (see the
header), so no contents are accepted without their type's rules. -/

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

/-- A valid open type value. -/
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

`Enc s v n` holds when `n` is the DER encoding of value `v` of schema `s`.
DER permits no alternative encodings (X.690 7.4), so for a given abstract
value the tree is fixed; for a TeletexString, X.690 11.4 fixes the escape
sequences and shifts (`TeletexContent`). Several `Value` terms can denote one abstract value
(`SameValue`): SET OF items in any order (X.690 8.12.3), a named-bit BIT
STRING with any number of trailing 0 bits (X.680 22.7), and a DEFAULT
component given as any of its default's terms. -/

mutual

/-- `SameValue s v w`: `v` and `w` are the same abstract value of `s`, though
the `Value` terms may differ. X.690 11.5 compares a component with its
DEFAULT value as abstract values, and two `Value` terms denote the same
abstract value when:
* they are a BIT STRING of a type with named bits that differ only in
  trailing 0 bits (X.680 22.7);
* they are SET OF values whose items match in some order (X.690 8.12.3: the
  order of SET OF items carries no meaning);
* their parts are the same, component by component (including a DEFAULT
  component, which always has a value). -/
inductive SameValue : Schema → Value → Value → Prop where
  | refl {s : Schema} {v : Value} : SameValue s v v
  | namedBits {sz : SizeRange} {b : List Bool} {i j : Nat} :
      SameValue (.bitString true sz) (.bitString (b ++ List.replicate i false))
        (.bitString (b ++ List.replicate j false))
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
      s.primKind = some k → ¬ s.IsNamedBits → PrimDecodes k c v → s.SizeOk v →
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
  | openType {n : Node} : OpenValid n → Enc .openType (.openType n) n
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
  | defaultOmitted {s : Schema} {d v : Value}
      {fs : List (Schema × Presence)} {vs : List (Option Value)} {ns : List Node} :
      SameValue s v d → EncFields fs vs ns →
      EncFields ((s, .default d) :: fs) (some v :: vs) ns

/-- Items of a SEQUENCE OF or SET OF, each encoded. -/
inductive EncItems : Schema → List Value → List Node → Prop where
  | nil {s : Schema} : EncItems s [] []
  | cons {s : Schema} {v : Value} {n : Node} {vs : List Value} {ns : List Node} :
      Enc s v n → EncItems s vs ns → EncItems s (v :: vs) (n :: ns)

end

/-! ## Decoding -/

/-- `b` is exactly the DER encoding of value `v` of schema `s`. -/
def Decodes (s : Schema) (b : Bytes) (v : Value) : Prop :=
  ∃ n, Enc s v n ∧ LengthsOk n ∧ n.encode = b

/-- `b` starts with the DER encoding of `v`, followed by `rest`. -/
def DecodesPrefix (s : Schema) (b : Bytes) (v : Value) (rest : Bytes) : Prop :=
  ∃ n, Enc s v n ∧ LengthsOk n ∧ b = n.encode ++ rest

/-- `b` starts with a valid open type encoding `n`, followed by `rest`. -/
def OpenPrefix (b : Bytes) (n : Node) (rest : Bytes) : Prop :=
  OpenValid n ∧ LengthsOk n ∧ b = n.encode ++ rest

/-- `b` is a valid DER message of schema `s`. -/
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
  /-- A BIT STRING with named bits fails its SIZE constraint only when no
  number of added trailing 0 bits meets it (X.690 11.2.2 NOTE 1; see
  `Enc.namedBits`). -/
  | primSizeNamed {sz : SizeRange} {h : Header} {c : Bytes} {bits : List Bool} :
      h.constructed = false → BitStringContent true c bits →
      (¬ ∃ k, sz.Contains (bits.length + k)) →
      ContentFails (.bitString true sz) h c .sizeConstraint
  | openType {h : Header} {c : Bytes} {e : Error} :
      OpenContentFails h c e → ContentFails .openType h c e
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
      readTlv c = .error e → FieldsFail (f :: fs) ext c e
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

/-- Splitting `c` into consecutive TLVs hits a header error. -/
inductive SplitFails : Bytes → Error → Prop where
  | here {c : Bytes} {e : Error} : readTlv c = .error e → SplitFails c e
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

/-- A schema is an untagged CHOICE or an untagged open type. -/
def Schema.IsChoiceOrOpen : Schema → Prop
  | .choice _ => True
  | .openType => True
  | _ => False

inductive WellFormed : Schema → Prop where
  | prim {s : Schema} {k : PrimKind} : s.primKind = some k → WellFormed s
  | openType : WellFormed .openType
  | sequence {fs : List (Schema × Presence)} {ext : Bool} :
      (∀ f, f ∈ fs → WellFormed f.1) → SeqTagsDistinct fs →
      -- a DEFAULT value is a value of the component's type (X.680 25.1)
      (∀ s d, (s, Presence.default d) ∈ fs → ∃ n, Enc s d n ∧ LengthsOk n) →
      WellFormed (.sequence fs ext)
  | sequenceOf {s : Schema} {sz : SizeRange} : WellFormed s → WellFormed (.sequenceOf s sz)
  | set {fs : List (Schema × Presence)} :
      (∀ f, f ∈ fs → WellFormed f.1) → PairwiseTagsDisjoint (fs.map Prod.fst) →
      (∀ s d, (s, Presence.default d) ∈ fs → ∃ n, Enc s d n ∧ LengthsOk n) →
      WellFormed (.set fs)
  | setOf {s : Schema} {sz : SizeRange} : WellFormed s → WellFormed (.setOf s sz)
  | choice {alts : List Schema} :
      alts ≠ [] → (∀ a, a ∈ alts → WellFormed a) → PairwiseTagsDisjoint alts →
      WellFormed (.choice alts)
  /-- X.680 31.2.9: IMPLICIT is not used on an untagged CHOICE or open type. -/
  | tagged {t : Tag} {m : TagMode} {s : Schema} :
      WellFormed s → (m = .implicit → ¬ s.IsChoiceOrOpen) → WellFormed (.tagged t m s)

/-! ## What an implementation must do -/

/-- A decoder meets the spec when, for every well-formed schema and every
input:
* every value it returns is the value the input encodes;
* it returns a value for every valid input;
* every error it returns names a rule the input breaks. -/
def DecoderCorrect (dec : Schema → Bytes → Except Error Value) : Prop :=
  ∀ s, WellFormed s → ∀ b,
    (∀ v, dec s b = .ok v → Decodes s b v) ∧
    ((∃ v, Decodes s b v) → ∃ v, dec s b = .ok v) ∧
    (∀ e, dec s b = .error e → MessageFails s b e)

/-- An encoder meets the spec when, for every well-formed schema and value,
what it produces is the DER encoding of that value, and it produces one
whenever the value has a DER encoding. -/
def EncoderCorrect (enc : Schema → Value → Option Bytes) : Prop :=
  ∀ s, WellFormed s → ∀ v,
    (∀ b, enc s v = some b → Decodes s b v) ∧
    ((∃ b, Decodes s b v) → ∃ b, enc s v = some b)

end Asn1Spec
