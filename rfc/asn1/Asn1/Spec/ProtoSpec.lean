import Charsets.Iso2022
import Charsets.Repertoire

/-! # DER for the types X.509 and private keys use

Overview table and verbatim standards quotes live in `Asn1/Spec/ProtoSpec/RfcQuotes1..3.lean`. -/

section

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

/-- The context-specific class tag with number `n` (X.680 8.1). -/
def Tag.ctx (n : Nat) : Tag := ⟨.contextSpecific, n⟩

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
  deriving Repr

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
these two standards". So a UTF8String holds the code positions ISO/IEC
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

end Asn1Spec

end
