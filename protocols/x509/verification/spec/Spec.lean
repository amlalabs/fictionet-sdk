/-
X.509 certificate specification, written from RFC 5280 sections 4.1 and 4.2.

This file states, independently of any implementation:

* which byte strings are certificates: exactly the DER encodings (X.690,
  which RFC 5280 section 4.1 names as the encoding) of values of the
  `Certificate` type of RFC 5280 section 4.1 and Appendix A;
* what each certificate means: the decoded `Parsed` value, every field,
  with each recognized extension decoded into its section 4.2 type;
* which inputs a parser must reject, which it may reject (and with which
  `Rejection`), and which it must accept;
* what an encoder must produce, and which rules a certificate issuer must
  follow (every MUST and MUST NOT of sections 4.1 and 4.2).

Where the RFC leaves a choice, the choice is stated as a set of allowed
outcomes (`Choice`, the recognized-extension set `Recognition`, and the
`IssuanceContext` facts that only the issuer knows).

Structure of the parser contract (`ParserSpec`):

* MUST reject: input that is not the DER encoding of a `Certificate`
  (this includes trailing bytes, BER-only forms, explicit DEFAULT values,
  unsorted SET OF, non-minimal integers and lengths); a recognized
  extension whose value is not the DER encoding of its section 4.2 type;
  a critical extension that is not recognized; a critical extension whose
  content cannot be processed (section 4.2).
* MAY reject: a certificate that breaks a MUST of sections 4.1 or 4.2
  that is checkable from the certificate alone (`CertRule`), or that uses
  a form the RFC lets applications refuse (`Choice`).
* MUST accept, with the exact decoded value: every other certificate.

Scope. In scope: all of section 4.1 (every TBSCertificate field), all
standard extensions of section 4.2.1 and both private extensions of
section 4.2.2, the naming attributes of section 4.1.2.4 with their
Appendix A syntaxes, the DER rules of X.690 for every type used, and the
name syntaxes that section 4.2.1.6 imports (RFC 1034 section 3.5 with
RFC 1123 section 2.1 for dNSName, RFC 2821 section 4.1.2 for rfc822Name,
RFC 3986 for uniformResourceIdentifier).

Left out, with reasons:

* Signature verification and the algorithm-specific contents of
  AlgorithmIdentifier parameters and subjectPublicKey (sections 4.1.1.2,
  4.1.1.3, 4.1.2.7): the RFC delegates them to RFC 3279, RFC 4055 and
  RFC 4491. Here parameters are any single DER value and keys are bit
  strings.
* Rules that relate this certificate to other certificates, CRLs or CA
  state (unique serial numbers per CA, unique subject DN per CA, subject
  matching the issuer field of certificates and CRLs the subject issues,
  encoding the subject of a CA like its issued certificates, verification
  of subjectAltName by the CA, contents of the CRL a distribution point
  names, the resources an access location points to): a single
  certificate's bytes cannot show them. Rules that need only facts the
  issuer knows are kept, as `IssuanceRule` over an `IssuanceContext`.
* Certification path validation (section 6) and name comparison and
  internationalized names (section 7): outside the sections this spec
  covers. The usage restrictions that sections 4.2.1.3, 4.2.1.9 and
  4.2.1.12 place on a single certificate are kept (`MayVerifyCertSignatures`,
  `MayVerifyCrlSignatures`, `PurposeMustBeRefused`).
* The key-usage bits listed beside each id-kp purpose in section 4.2.1.12:
  they are ASN.1 comments ("may be consistent"), not requirements.
* The internal structure of x400Address (ORAddress, X.411): carried as the
  DER contents of its SEQUENCE. No Internet stack that uses this profile
  (TLS, IPsec, S/MIME) reads ORAddress, and RFC 5280 states no rule about it.
* LDAP URI contents in CRL distribution points and access descriptions
  (RFC 4516 <dn> and <attrdesc> fields): Fictionet stacks fetch CRLs, OCSP
  and issuer certificates over HTTP; LDAP is not among their protocols.
  Such URIs are still checked against the RFC 3986 grammar where 4.2.1.6
  requires it.
* "The use of the DNS representation for Internet mail addresses MUST NOT
  be used" (4.2.1.6): subscriber.example.com is a valid dNSName; whether it
  stands for a mailbox is not in the bytes.
* "Object identifiers used to identify key purposes MUST be assigned in
  accordance with IANA or ITU-T Recommendation X.660" (4.2.1.12): who
  assigned an OID is not in the bytes.
* TeletexString (T.61) repertoire: each octet counts as one character.
  RFC 5280 keeps TeletexString only for backward compatibility and gives
  no rule on its contents.
* Inside open types (ANY: algorithm parameters, attribute values of
  unknown types, otherName values, unknown policy qualifiers): the DER
  value rules are enforced for every universal type RFC 5280 uses; for a
  universal SET the spec accepts either SET ordering (by tag) or SET OF
  ordering (by encoding), since the open type does not say which it is;
  REAL, RELATIVE-OID and other universal types RFC 5280 never uses are
  checked at the TLV level only.
* Extensions defined outside RFC 5280: a parser that recognizes one is
  outside this spec; here every extension not in `knownExtensionOids` is
  unrecognized.
-/

namespace X509Spec

open Classical

noncomputable section

/-! ## Bytes and characters -/

abbrev Bytes := List UInt8

def Bytes.codes (b : Bytes) : List Nat := b.map UInt8.toNat

def isUpper (c : Nat) : Prop := 65 ≤ c ∧ c ≤ 90
def isLower (c : Nat) : Prop := 97 ≤ c ∧ c ≤ 122
def isAlpha (c : Nat) : Prop := isUpper c ∨ isLower c
def isDigit (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57
def isHexDig (c : Nat) : Prop := isDigit c ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102)
def isLetDig (c : Nat) : Prop := isAlpha c ∨ isDigit c
def isLdh (c : Nat) : Prop := isLetDig c ∨ c = 45

/-- ASCII case folding for ABNF literal strings, which are case-insensitive
(RFC 2234 section 2.3). -/
def foldCase (c : Nat) : Nat := if isUpper c then c + 32 else c

def CiEq (a b : List Nat) : Prop := a.map foldCase = b.map foldCase

/-- Decimal value of a digit string. -/
def decValue (s : List Nat) : Nat := s.foldl (fun acc c => acc * 10 + (c - 48)) 0

/-! ## Part 1. DER (X.690), the encoding RFC 5280 section 4.1 requires

"For signature calculation, the data that is to be signed is encoded using
the ASN.1 distinguished encoding rules (DER) [X.690]" (section 4.1). A
certificate is exactly the DER encoding of a `Certificate` value. -/

/-- Minimal base-128 digits, most significant first (X.690 8.1.2.4.2 and
8.19.2: the leading octet of a subidentifier or tag number is never 0x80). -/
def base128 (n : Nat) : List Nat :=
  if _h : n < 128 then [n] else base128 (n / 128) ++ [n % 128]
termination_by n
decreasing_by omega

/-- Set bit 8 on every base-128 digit but the last (X.690 8.1.2.4.2, 8.19.2). -/
def setHigh : List Nat → List Nat
  | [] => []
  | [d] => [d]
  | d :: ds => (d + 128) :: setHigh ds

/-- Minimal big-endian base-256 digits of a positive length (X.690 8.1.3.5,
10.1: no leading zero octet in the long form). -/
def be256 (n : Nat) : List Nat :=
  if _h : n < 256 then [n] else be256 (n / 256) ++ [n % 256]
termination_by n
decreasing_by omega

/-- Fixed-width big-endian encoding of `v` in `k` octets. -/
def fixedBE (k v : Nat) : List Nat :=
  (List.range k).reverse.map (fun i => v / 256 ^ i % 256)

inductive TagClass where
  | universal
  | application
  | context
  | priv
  deriving DecidableEq, Repr

structure Tag where
  cls : TagClass
  num : Nat
  deriving DecidableEq, Repr

def TagClass.bits : TagClass → Nat
  | .universal => 0x00
  | .application => 0x40
  | .context => 0x80
  | .priv => 0xC0

def TagClass.rank : TagClass → Nat
  | .universal => 0
  | .application => 1
  | .context => 2
  | .priv => 3

/-- Identifier octets (X.690 8.1.2): low-tag-number form for tag numbers up
to 30, high-tag-number form with minimal base-128 digits from 31 on. -/
def identOctets (t : Tag) (constructed : Bool) : List Nat :=
  let lead := t.cls.bits + (if constructed then 0x20 else 0)
  if t.num ≤ 30 then [lead + t.num]
  else (lead + 31) :: setHigh (base128 t.num)

/-- Length octets (X.690 8.1.3, 10.1): definite form only; short form below
128; otherwise the long form with the fewest octets. -/
def lengthOctets (n : Nat) : List Nat :=
  if n < 128 then [n] else (0x80 + (be256 n).length) :: be256 n

/-- X.690 8.1.3.5 c): the long-form initial octet 0xFF is reserved, so at
most 126 subsequent length octets. -/
def LengthEncodable (n : Nat) : Prop := n < 128 ∨ (be256 n).length ≤ 126

def tlv (t : Tag) (constructed : Bool) (content : Bytes) : Bytes :=
  (identOctets t constructed ++ lengthOctets content.length).map UInt8.ofNat ++ content

/-- A DER value: primitive (content octets) or constructed (a list of
values). The primitive/constructed bit comes from the constructor. -/
inductive Der where
  | prim (t : Tag) (content : Bytes)
  | cons (t : Tag) (children : List Der)
  deriving Repr

def Der.tag : Der → Tag
  | .prim t _ => t
  | .cons t _ => t

mutual
def Der.encode : Der → Bytes
  | .prim t c => tlv t false c
  | .cons t cs => tlv t true (Der.encodeAll cs)

def Der.encodeAll : List Der → Bytes
  | [] => []
  | d :: ds => Der.encode d ++ Der.encodeAll ds
end

def tU (n : Nat) : Tag := ⟨.universal, n⟩
def tC (n : Nat) : Tag := ⟨.context, n⟩

/-! ### Content octets of the universal types -/

/-- Minimal two's complement, big-endian (X.690 8.3.2: the first nine bits
are never all zero or all one). -/
def intBytes (v : Int) : List Nat :=
  if h : -128 ≤ v ∧ v < 128 then [(v % 256).toNat]
  else intBytes (v / 256) ++ [(v % 256).toNat]
termination_by v.natAbs
decreasing_by omega

def intContent (v : Int) : Bytes := (intBytes v).map UInt8.ofNat

/-- BOOLEAN content (X.690 8.2, 11.1: TRUE is 0xFF in DER). -/
def boolContent (b : Bool) : Bytes := if b then [0xFF] else [0x00]

def bitsValue (bs : List Bool) : Nat :=
  bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- BIT STRING content (X.690 8.6, 11.2.1): one octet giving the number of
unused bits, then the bits, first bit in bit 8 of the first octet, unused
bits zero. The empty bit string is the single octet 0x00. -/
def bitContent (bs : List Bool) : Bytes :=
  let unused := (8 - bs.length % 8) % 8
  let padded := bs ++ List.replicate unused false
  (unused :: fixedBE ((bs.length + 7) / 8) (bitsValue padded)).map UInt8.ofNat

/-- A bit string of a type with a named bit list has no trailing zero bits
in DER (X.690 11.2.2). -/
def NoTrailingZero (bs : List Bool) : Prop := bs.getLast? ≠ some false

/-- An OBJECT IDENTIFIER, as its arcs. -/
abbrev Oid := List Nat

/-- X.690 8.19.4: at least two arcs; the first is 0, 1 or 2; under 0 and 1
the second is below 40. -/
def OidValid : Oid → Prop
  | a :: b :: _ => a ≤ 2 ∧ (a < 2 → b < 40)
  | _ => False

def oidSubids : Oid → List Nat
  | a :: b :: r => (40 * a + b) :: r
  | o => o

/-- OBJECT IDENTIFIER content (X.690 8.19): subidentifiers in minimal
base-128, the first combining the first two arcs. -/
def oidContent (o : Oid) : Bytes :=
  ((oidSubids o).flatMap (fun s => setHigh (base128 s))).map UInt8.ofNat

/-! ### Character string types (X.680 clause 41, RFC 3629) -/

inductive StrKind where
  | utf8
  | numeric
  | printable
  | teletex
  | ia5
  | visible
  | universal
  | bmp
  deriving DecidableEq, Repr

def StrKind.tagNum : StrKind → Nat
  | .utf8 => 12
  | .numeric => 18
  | .printable => 19
  | .teletex => 20
  | .ia5 => 22
  | .visible => 26
  | .universal => 28
  | .bmp => 30

def StrKind.ofTagNum : Nat → Option StrKind
  | 12 => some .utf8
  | 18 => some .numeric
  | 19 => some .printable
  | 20 => some .teletex
  | 22 => some .ia5
  | 26 => some .visible
  | 28 => some .universal
  | 30 => some .bmp
  | _ => none

/-- PrintableString repertoire (X.680 41.4): A-Z a-z 0-9 space ' ( ) + , - . / : = ? -/
def isPrintableChar (c : Nat) : Prop :=
  isAlpha c ∨ isDigit c ∨ c ∈ [32, 39, 40, 41, 43, 44, 45, 46, 47, 58, 61, 63]

abbrev utf8Tail (t : Nat) : Prop := 0x80 ≤ t ∧ t ≤ 0xBF

/-- Number of characters of a well-formed UTF-8 string (RFC 3629 section 4:
no overlong forms, no surrogates, nothing above U+10FFFF), or none. -/
def utf8Count : List Nat → Option Nat
  | [] => some 0
  | b :: rest =>
    if b < 0x80 then (utf8Count rest).map (· + 1)
    else match rest with
      | [] => none
      | t1 :: r1 =>
        if 0xC2 ≤ b ∧ b ≤ 0xDF ∧ utf8Tail t1 then (utf8Count r1).map (· + 1)
        else match r1 with
          | [] => none
          | t2 :: r2 =>
            if ((b = 0xE0 ∧ 0xA0 ≤ t1 ∧ t1 ≤ 0xBF) ∨ (0xE1 ≤ b ∧ b ≤ 0xEC ∧ utf8Tail t1) ∨
                (b = 0xED ∧ 0x80 ≤ t1 ∧ t1 ≤ 0x9F) ∨ (0xEE ≤ b ∧ b ≤ 0xEF ∧ utf8Tail t1)) ∧
               utf8Tail t2 then (utf8Count r2).map (· + 1)
            else match r2 with
              | [] => none
              | t3 :: r3 =>
                if ((b = 0xF0 ∧ 0x90 ≤ t1 ∧ t1 ≤ 0xBF) ∨ (0xF1 ≤ b ∧ b ≤ 0xF3 ∧ utf8Tail t1) ∨
                    (b = 0xF4 ∧ 0x80 ≤ t1 ∧ t1 ≤ 0x8F)) ∧ utf8Tail t2 ∧ utf8Tail t3
                then (utf8Count r3).map (· + 1)
                else none

/-- BMPString: UCS-2 code units, big-endian, each a BMP character (no
surrogate code points). -/
def ucs2Count : List Nat → Option Nat
  | [] => some 0
  | a :: b :: r =>
    if 0xD800 ≤ a * 256 + b ∧ a * 256 + b ≤ 0xDFFF then none else (ucs2Count r).map (· + 1)
  | _ => none

/-- UniversalString: UCS-4 code points, big-endian, each at most U+10FFFF
and not a surrogate. -/
def ucs4Count : List Nat → Option Nat
  | [] => some 0
  | a :: b :: c :: d :: r =>
    let u := ((a * 256 + b) * 256 + c) * 256 + d
    if u > 0x10FFFF ∨ (0xD800 ≤ u ∧ u ≤ 0xDFFF) then none else (ucs4Count r).map (· + 1)
  | _ => none

/-- Character count of a string of the given kind, or none when the content
is not in the type's repertoire. SIZE constraints count characters. -/
noncomputable def strChars (k : StrKind) (c : Bytes) : Option Nat :=
  let n := c.codes
  match k with
  | .utf8 => utf8Count n
  | .numeric => if ∀ x ∈ n, isDigit x ∨ x = 32 then some n.length else none
  | .printable => if ∀ x ∈ n, isPrintableChar x then some n.length else none
  | .teletex => some n.length
  | .ia5 => if ∀ x ∈ n, x < 128 then some n.length else none
  | .visible => if ∀ x ∈ n, 32 ≤ x ∧ x ≤ 126 then some n.length else none
  | .universal => ucs4Count n
  | .bmp => ucs2Count n

/-- A character string value: its type and its content octets. -/
structure Str where
  kind : StrKind
  content : Bytes
  deriving Repr

def Str.der (s : Str) : Der := .prim (tU s.kind.tagNum) s.content

/-- The string's characters lie in its type's repertoire and number between
`lo` and `hi` (`hi = none` is MAX). -/
def Str.SizeIn (s : Str) (lo : Nat) (hi : Option Nat) : Prop :=
  ∃ n, strChars s.kind s.content = some n ∧ lo ≤ n ∧ (∀ h, hi = some h → n ≤ h)

/-! ### UTCTime and GeneralizedTime (X.690 11.7, 11.8; RFC 5280 4.1.2.5) -/

structure DateTime where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  /-- Fractional-second digits (GeneralizedTime only). -/
  frac : List Nat
  deriving DecidableEq, Repr

def isLeapYear (y : Nat) : Prop := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

noncomputable def daysIn (y m : Nat) : Nat :=
  if m = 2 then (if isLeapYear y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- A calendar date and time of day, Gregorian. Seconds may be 60 (a leap
second, allowed by ISO 8601 which both time types follow); applications may
refuse it (`Choice.leapSecond`). Fractional digits omit trailing zeros
(X.690 11.7.3). -/
def DateTime.Valid (d : DateTime) : Prop :=
  1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysIn d.year d.month ∧
  d.hour ≤ 23 ∧ d.minute ≤ 59 ∧ d.second ≤ 60 ∧
  (∀ x ∈ d.frac, x ≤ 9) ∧ d.frac.getLast? ≠ some 0

def digits2 (n : Nat) : List Nat := [48 + n / 10 % 10, 48 + n % 10]
def digits4 (n : Nat) : List Nat := [48 + n / 1000 % 10, 48 + n / 100 % 10, 48 + n / 10 % 10, 48 + n % 10]

/-- UTCTime in DER: YYMMDDHHMMSSZ (X.690 11.8; RFC 5280 4.1.2.5.1). YY of
50 or more means 19YY, below 50 means 20YY, so the year is 1950..2049. -/
def utcContent (d : DateTime) : Bytes :=
  (digits2 (d.year % 100) ++ digits2 d.month ++ digits2 d.day ++ digits2 d.hour ++
    digits2 d.minute ++ digits2 d.second ++ [90]).map UInt8.ofNat

def UtcOk (d : DateTime) : Prop := d.Valid ∧ 1950 ≤ d.year ∧ d.year ≤ 2049 ∧ d.frac = []

/-- GeneralizedTime in DER: YYYYMMDDHHMMSS[.f+]Z with the point option "."
and no trailing zeros (X.690 11.7). -/
def genContent (d : DateTime) : Bytes :=
  (digits4 d.year ++ digits2 d.month ++ digits2 d.day ++ digits2 d.hour ++
    digits2 d.minute ++ digits2 d.second ++
    (if d.frac = [] then [] else 46 :: d.frac.map (· + 48)) ++ [90]).map UInt8.ofNat

def GenOk (d : DateTime) : Prop := d.Valid ∧ d.year ≤ 9999

/-! ### Ordering rules for SET OF (X.690 11.6) -/

def lexLe : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ lexLe xs ys)

/-- X.690 11.6: SET OF components ascend as octet strings, the shorter
padded at its end with zero octets. -/
def derSetLe (a b : Bytes) : Prop :=
  let n := max a.length b.length
  lexLe (a.codes ++ List.replicate (n - a.length) 0) (b.codes ++ List.replicate (n - b.length) 0)

def tagLe (a b : Tag) : Prop :=
  a.cls.rank < b.cls.rank ∨ (a.cls.rank = b.cls.rank ∧ a.num ≤ b.num)

/-- Every adjacent pair is ordered. -/
def Chain {α : Type} (r : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => r a b ∧ Chain r (b :: rest)

def SetOfOrdered (cs : List Der) : Prop := Chain derSetLe (cs.map Der.encode)

/-! ### Well-formed DER values (any type)

Rules that hold for every DER value whatever its ASN.1 type. A typed value
in this spec is also required to be well formed, so these rules apply to
every TLV of a certificate, including open-type (ANY) contents. -/

/-- X.690 8.1.2.5 and 10.2: universal types whose encoding is constructed. -/
def universalConstructed (n : Nat) : Prop := n ∈ [8, 11, 16, 17, 29]

def UniversalPrimOk (n : Nat) (c : Bytes) : Prop :=
  match n with
  | 0 => False                                          -- end-of-contents, BER only
  | 1 => c = boolContent true ∨ c = boolContent false   -- 11.1
  | 2 => ∃ v, intContent v = c                          -- 8.3.2
  | 3 => ∃ bs, bitContent bs = c                        -- 8.6, 11.2.1
  | 5 => c = []                                         -- 8.8
  | 6 => ∃ o, OidValid o ∧ oidContent o = c             -- 8.19
  | 10 => ∃ v, intContent v = c                         -- 8.4
  | 23 => ∃ d, UtcOk d ∧ utcContent d = c               -- 11.8
  | 24 => ∃ d, GenOk d ∧ genContent d = c               -- 11.7
  | n =>
    if universalConstructed n then False
    else match StrKind.ofTagNum n with
      | some k => strChars k c ≠ none
      | none => True

def ConsOk (t : Tag) (cs : List Der) : Prop :=
  t.cls = .universal →
    universalConstructed t.num ∧
    (t.num = 17 → SetOfOrdered cs ∨ Chain tagLe (cs.map Der.tag))

inductive Der.WF : Der → Prop
  | prim {t : Tag} {c : Bytes} :
      LengthEncodable c.length →
      (t.cls = .universal → UniversalPrimOk t.num c) →
      Der.WF (.prim t c)
  | cons {t : Tag} {cs : List Der} :
      LengthEncodable (Der.encodeAll cs).length →
      (∀ d ∈ cs, Der.WF d) →
      ConsOk t cs →
      Der.WF (.cons t cs)

/-- A byte string is one well-formed DER value. -/
def IsDerValue (b : Bytes) : Prop := ∃ d, Der.WF d ∧ d.encode = b

/-! ### Typed helpers -/

def seqDer (cs : List Der) : Der := .cons (tU 16) cs
def setDer (cs : List Der) : Der := .cons (tU 17) cs
def intDer (v : Int) : Der := .prim (tU 2) (intContent v)
def boolDer (b : Bool) : Der := .prim (tU 1) (boolContent b)
def oidDer (o : Oid) : Der := .prim (tU 6) (oidContent o)
def octetsDer (b : Bytes) : Der := .prim (tU 4) b
def bitsDer (bs : List Bool) : Der := .prim (tU 3) (bitContent bs)

def optDer {α : Type} (x : Option α) (f : α → Der) : List Der :=
  match x with
  | some a => [f a]
  | none => []

/-! ## Part 2. Name syntaxes imported by section 4.2.1.6 -/

/-- RFC 1034 3.5, as changed by RFC 1123 2.1: a label starts and ends with
a letter or digit, has letters, digits and hyphens inside, and is at most
63 characters. -/
def DnsLabel (l : List Nat) : Prop :=
  1 ≤ l.length ∧ l.length ≤ 63 ∧ (∀ c ∈ l, isLdh c) ∧
  (∀ c, l.head? = some c → isLetDig c) ∧ (∀ c, l.getLast? = some c → isLetDig c)

/-- <subdomain> of RFC 1034 3.5: labels joined by dots; the whole name is
at most 255 octets in wire form (RFC 1034 3.1). -/
def DnsSubdomain (s : List Nat) : Prop :=
  ∃ labels : List (List Nat), labels ≠ [] ∧ (∀ l ∈ labels, DnsLabel l) ∧
    s = [46].intercalate labels ∧ (labels.map (fun l => l.length + 1)).sum + 1 ≤ 255

/-- "preferred name syntax" (RFC 1034 3.5): <domain> ::= <subdomain> | " ". -/
def DnsPreferred (s : List Nat) : Prop := s = [32] ∨ DnsSubdomain s

/-- A dNSName whose leftmost label is the wildcard "*". RFC 5280 4.2.1.6
leaves wildcard semantics to applications ("Applications with specific
requirements MAY use such names"). -/
def DnsWildcard (s : List Nat) : Prop := ∃ rest, s = [42, 46] ++ rest ∧ DnsSubdomain rest

/-! ### RFC 2821 4.1.2 Mailbox (the rfc822Name syntax, RFC 5280 4.2.1.6)

RFC 2821 also says ASCII control characters (0-31, 127) MUST NOT be used in
mailbox names; with that, qtext loses NO-WS-CTL and quoted-pair is a
backslash and one printable character or space (RFC 2822 3.2.2, obs-qp). -/

/-- atext (RFC 2822 3.2.4). -/
def isAtext (c : Nat) : Prop :=
  isAlpha c ∨ isDigit c ∨
  c ∈ [33, 35, 36, 37, 38, 39, 42, 43, 45, 47, 61, 63, 94, 95, 96, 123, 124, 125, 126]

def Atom (a : List Nat) : Prop := a ≠ [] ∧ ∀ c ∈ a, isAtext c

def DotString (s : List Nat) : Prop :=
  ∃ atoms : List (List Nat), atoms ≠ [] ∧ (∀ a ∈ atoms, Atom a) ∧ s = [46].intercalate atoms

def isQtext (c : Nat) : Prop := c = 33 ∨ (35 ≤ c ∧ c ≤ 91) ∨ (93 ≤ c ∧ c ≤ 126)

/-- A run of characters from `ok` and quoted pairs (backslash, then a
character 32..126). -/
inductive Quoted (ok : Nat → Prop) : List Nat → Prop
  | nil : Quoted ok []
  | char {c : Nat} {r : List Nat} : ok c → Quoted ok r → Quoted ok (c :: r)
  | pair {c : Nat} {r : List Nat} : 32 ≤ c → c ≤ 126 → Quoted ok r → Quoted ok (92 :: c :: r)

def QuotedString (s : List Nat) : Prop := ∃ inner, s = 34 :: inner ++ [34] ∧ Quoted isQtext inner

def LocalPart (s : List Nat) : Prop := DotString s ∨ QuotedString s

/-- sub-domain = Let-dig [Ldh-str] (RFC 2821 4.1.2, 4.1.3). -/
def SubDomain (s : List Nat) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s, isLdh c) ∧ (∀ c, s.head? = some c → isLetDig c) ∧
  (∀ c, s.getLast? = some c → isLetDig c)

/-- Snum = 1*3DIGIT, value 0..255 (RFC 2821 4.1.3). -/
def Snum (s : List Nat) : Prop := 1 ≤ s.length ∧ s.length ≤ 3 ∧ (∀ c ∈ s, isDigit c) ∧ decValue s ≤ 255

def IPv4AddressLiteral (s : List Nat) : Prop :=
  ∃ a b c d, Snum a ∧ Snum b ∧ Snum c ∧ Snum d ∧ s = a ++ [46] ++ b ++ [46] ++ c ++ [46] ++ d

def H16 (g : List Nat) : Prop := 1 ≤ g.length ∧ g.length ≤ 4 ∧ ∀ c ∈ g, isHexDig c

/-- `s` is the groups `gs` joined by colons. -/
def HexGroups (s : List Nat) (gs : List (List Nat)) : Prop :=
  (∀ g ∈ gs, H16 g) ∧ s = [58].intercalate gs

/-- IPv6-addr of RFC 2821 4.1.3. -/
def IPv6Addr2821 (s : List Nat) : Prop :=
  (∃ gs, gs.length = 8 ∧ HexGroups s gs) ∨
  (∃ a b ga gb, s = a ++ [58, 58] ++ b ∧ HexGroups a ga ∧ HexGroups b gb ∧
     ga.length ≤ 6 ∧ gb.length ≤ 6 ∧ ga.length + gb.length ≤ 6) ∨
  (∃ a v4 gs, s = a ++ [58] ++ v4 ∧ gs.length = 6 ∧ HexGroups a gs ∧ IPv4AddressLiteral v4) ∨
  (∃ a b v4 ga gb, s = a ++ [58, 58] ++ b ++ v4 ∧ HexGroups a ga ∧
     ((gb = [] ∧ b = []) ∨ (gb ≠ [] ∧ ∃ b', b = b' ++ [58] ∧ HexGroups b' gb)) ∧
     ga.length ≤ 4 ∧ gb.length ≤ 4 ∧ ga.length + gb.length ≤ 4 ∧ IPv4AddressLiteral v4)

/-- Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig -/
def LdhStr (s : List Nat) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s, isLdh c) ∧ (∀ c, s.getLast? = some c → isLetDig c)

/-- dtext without controls (RFC 2822 3.4.1, with the RFC 2821 rule). -/
def isDtext (c : Nat) : Prop := (33 ≤ c ∧ c ≤ 90) ∨ (94 ≤ c ∧ c ≤ 126)

def AddressLiteral (s : List Nat) : Prop :=
  IPv4AddressLiteral s ∨
  (∃ tag a, s = tag ++ a ∧ CiEq tag [73, 80, 118, 54, 58] ∧ IPv6Addr2821 a) ∨
  (∃ tag d, s = tag ++ [58] ++ d ∧ LdhStr tag ∧ d ≠ [] ∧ Quoted isDtext d)

/-- Domain = (sub-domain 1*("." sub-domain)) / address-literal -/
def MailDomain (s : List Nat) : Prop :=
  (∃ subs : List (List Nat), 2 ≤ subs.length ∧ (∀ x ∈ subs, SubDomain x) ∧ s = [46].intercalate subs) ∨
  (∃ lit, s = 91 :: lit ++ [93] ∧ AddressLiteral lit)

/-- Mailbox = Local-part "@" Domain -/
def Mailbox (s : List Nat) : Prop := ∃ lp d, s = lp ++ [64] ++ d ∧ LocalPart lp ∧ MailDomain d

/-! ### RFC 3986 URI (the uniformResourceIdentifier syntax, RFC 5280 4.2.1.6) -/

def isUnreserved (c : Nat) : Prop := isAlpha c ∨ isDigit c ∨ c ∈ [45, 46, 95, 126]
def isSubDelim (c : Nat) : Prop := c ∈ [33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61]

/-- *( ok / pct-encoded ) -/
inductive PctRun (ok : Nat → Prop) : List Nat → Prop
  | nil : PctRun ok []
  | char {c : Nat} {r : List Nat} : ok c → PctRun ok r → PctRun ok (c :: r)
  | pct {h1 h2 : Nat} {r : List Nat} : isHexDig h1 → isHexDig h2 → PctRun ok r → PctRun ok (37 :: h1 :: h2 :: r)

def isPcharPlain (c : Nat) : Prop := isUnreserved c ∨ isSubDelim c ∨ c = 58 ∨ c = 64

def Segment (s : List Nat) : Prop := PctRun isPcharPlain s
def SegmentNz (s : List Nat) : Prop := s ≠ [] ∧ Segment s

def slashSegments (segs : List (List Nat)) : List Nat := segs.flatMap (fun g => 47 :: g)

def PathAbempty (s : List Nat) : Prop := ∃ segs, (∀ g ∈ segs, Segment g) ∧ s = slashSegments segs

def PathAbsolute (s : List Nat) : Prop :=
  s = [47] ∨ ∃ first segs, SegmentNz first ∧ (∀ g ∈ segs, Segment g) ∧ s = 47 :: first ++ slashSegments segs

def PathRootless (s : List Nat) : Prop :=
  ∃ first segs, SegmentNz first ∧ (∀ g ∈ segs, Segment g) ∧ s = first ++ slashSegments segs

def Scheme (s : List Nat) : Prop :=
  ∃ c r, s = c :: r ∧ isAlpha c ∧ ∀ x ∈ r, isAlpha x ∨ isDigit x ∨ x ∈ [43, 45, 46]

/-- dec-octet: 0..255 without leading zeros. -/
def DecOctet (s : List Nat) : Prop :=
  Snum s ∧ (s.length = 1 ∨ ∀ c, s.head? = some c → c ≠ 48)

def IPv4address (s : List Nat) : Prop :=
  ∃ a b c d, DecOctet a ∧ DecOctet b ∧ DecOctet c ∧ DecOctet d ∧ s = a ++ [46] ++ b ++ [46] ++ c ++ [46] ++ d

/-- The part of an IPv6address after "::" (or the whole address without
one): nothing, h16 groups, or h16 groups ending in an IPv4address, which
counts as two groups. `n` is the group count. -/
def V6Tail (s : List Nat) (n : Nat) : Prop :=
  (s = [] ∧ n = 0) ∨
  (∃ gs, gs ≠ [] ∧ HexGroups s gs ∧ n = gs.length) ∨
  (∃ v4, IPv4address v4 ∧ s = v4 ∧ n = 2) ∨
  (∃ a gs v4, gs ≠ [] ∧ HexGroups a gs ∧ IPv4address v4 ∧ s = a ++ [58] ++ v4 ∧ n = gs.length + 2)

/-- IPv6address of RFC 3986 3.2.2: its nine alternatives say exactly that
there are eight groups without "::", or at most seven with one "::", where
a trailing IPv4address counts as two groups and follows the "::" if any. -/
def IPv6address (s : List Nat) : Prop :=
  (s ≠ [] ∧ V6Tail s 8) ∨
  (∃ a ga b n, s = a ++ [58, 58] ++ b ∧ HexGroups a ga ∧ V6Tail b n ∧ ga.length + n ≤ 7)

/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) -/
def IPvFuture (s : List Nat) : Prop :=
  ∃ v h r, s = [v] ++ h ++ [46] ++ r ∧ foldCase v = 118 ∧ h ≠ [] ∧ (∀ c ∈ h, isHexDig c) ∧
    r ≠ [] ∧ ∀ c ∈ r, isUnreserved c ∨ isSubDelim c ∨ c = 58

def IPLiteral (s : List Nat) : Prop := ∃ inner, s = 91 :: inner ++ [93] ∧ (IPv6address inner ∨ IPvFuture inner)

def RegName (s : List Nat) : Prop := PctRun (fun c => isUnreserved c ∨ isSubDelim c) s

def UriHost (s : List Nat) : Prop := IPLiteral s ∨ IPv4address s ∨ RegName s

/-- authority = [ userinfo "@" ] host [ ":" port ], with the host further
restricted by `hostOk`. -/
def Authority (hostOk : List Nat → Prop) (s : List Nat) : Prop :=
  ∃ ui h pt, s = ui ++ h ++ pt ∧
    (ui = [] ∨ ∃ u, ui = u ++ [64] ∧ PctRun (fun c => isUnreserved c ∨ isSubDelim c ∨ c = 58) u) ∧
    UriHost h ∧ hostOk h ∧
    (pt = [] ∨ ∃ p, pt = 58 :: p ∧ ∀ c ∈ p, isDigit c)

def HierPart (hostOk : List Nat → Prop) (s : List Nat) : Prop :=
  (∃ a p, s = [47, 47] ++ a ++ p ∧ Authority hostOk a ∧ PathAbempty p) ∨
  PathAbsolute s ∨ PathRootless s ∨ s = []

def QueryOrFragment (s : List Nat) : Prop := PctRun (fun c => isPcharPlain c ∨ c = 47 ∨ c = 63) s

/-- URI = scheme ":" hier-part [ "?" query ] [ "#" fragment ] (RFC 3986 3).
`ssp` is the scheme-specific part: hier-part with its query. -/
def UriWith (hostOk : List Nat → Prop) (s : List Nat) (ssp : List Nat) : Prop :=
  ∃ sch h q f, s = sch ++ [58] ++ h ++ q ++ f ∧ ssp = h ++ q ∧ Scheme sch ∧ HierPart hostOk h ∧
    (q = [] ∨ ∃ q', q = 63 :: q' ∧ QueryOrFragment q') ∧
    (f = [] ∨ ∃ f', f = 35 :: f' ∧ QueryOrFragment f')

def Uri3986 (s : List Nat) : Prop := ∃ ssp, UriWith (fun _ => True) s ssp

/-- RFC 5280 4.2.1.6: an RFC 3986 URI, not relative, with a scheme and a
non-empty scheme-specific part; when it has an authority, its host is a
fully qualified domain name or an IP address. -/
def Uri5280 (s : List Nat) : Prop :=
  ∃ ssp, ssp ≠ [] ∧
    UriWith (fun h => DnsSubdomain h ∨ IPv4address h ∨ ∃ i, h = 91 :: i ++ [93] ∧ IPv6address i) s ssp

/-! ## Part 3. Certificate structure (RFC 5280 4.1, Appendix A.1) -/

/-- AlgorithmIdentifier (4.1.1.2): parameters are ANY DEFINED BY algorithm. -/
structure AlgorithmIdentifier where
  algorithm : Oid
  parameters : Option Der
  deriving Repr

def AlgorithmIdentifier.der (a : AlgorithmIdentifier) : Der :=
  seqDer ([oidDer a.algorithm] ++ optDer a.parameters id)

/-- AttributeTypeAndValue (4.1.2.4): the value is ANY DEFINED BY type. -/
structure ATV where
  type : Oid
  value : Der
  deriving Repr

def ATV.der (a : ATV) : Der := seqDer [oidDer a.type, a.value]

/-- RelativeDistinguishedName ::= SET SIZE (1..MAX) OF AttributeTypeAndValue -/
abbrev RDN := List ATV

/-- Name ::= CHOICE { rdnSequence RDNSequence } (4.1.2.4). -/
abbrev DName := List RDN

def rdnDer (r : RDN) : Der := setDer (r.map ATV.der)
def DName.der (n : DName) : Der := seqDer (n.map rdnDer)

def RDN.Syntax (r : RDN) : Prop :=
  r ≠ [] ∧ (∀ a ∈ r, OidValid a.type) ∧ SetOfOrdered (r.map ATV.der)

def DName.Syntax (n : DName) : Prop := ∀ r ∈ n, RDN.Syntax r

/-- Time ::= CHOICE { utcTime UTCTime, generalTime GeneralizedTime } -/
inductive Time where
  | utc (d : DateTime)
  | gen (d : DateTime)
  deriving Repr

def Time.der : Time → Der
  | .utc d => .prim (tU 23) (utcContent d)
  | .gen d => .prim (tU 24) (genContent d)

def Time.Syntax : Time → Prop
  | .utc d => UtcOk d
  | .gen d => GenOk d

def Time.dateTime : Time → DateTime
  | .utc d => d
  | .gen d => d

structure Validity where
  notBefore : Time
  notAfter : Time
  deriving Repr

def Validity.der (v : Validity) : Der := seqDer [v.notBefore.der, v.notAfter.der]

structure SubjectPublicKeyInfo where
  algorithm : AlgorithmIdentifier
  subjectPublicKey : List Bool
  deriving Repr

def SubjectPublicKeyInfo.der (s : SubjectPublicKeyInfo) : Der :=
  seqDer [s.algorithm.der, bitsDer s.subjectPublicKey]

/-- Extension (4.1, 4.2): critical is BOOLEAN DEFAULT FALSE, so DER omits it
when false (X.690 11.5). extnValue holds the DER encoding of the
extension's own type. -/
structure Extension where
  extnID : Oid
  critical : Bool
  extnValue : Bytes
  deriving Repr

def Extension.der (e : Extension) : Der :=
  seqDer ([oidDer e.extnID] ++ (if e.critical then [boolDer true] else []) ++ [octetsDer e.extnValue])

/-- TBSCertificate (4.1, 4.1.2). `version` is the INTEGER value (v1 = 0,
v2 = 1, v3 = 2); [0] EXPLICIT Version DEFAULT v1, so DER omits it when 0. -/
structure TBSCertificate where
  version : Int
  serialNumber : Int
  signature : AlgorithmIdentifier
  issuer : DName
  validity : Validity
  subject : DName
  subjectPublicKeyInfo : SubjectPublicKeyInfo
  issuerUniqueID : Option (List Bool)
  subjectUniqueID : Option (List Bool)
  extensions : Option (List Extension)
  deriving Repr

def TBSCertificate.der (t : TBSCertificate) : Der :=
  seqDer (
    (if t.version = 0 then [] else [.cons (tC 0) [intDer t.version]]) ++
    [intDer t.serialNumber, t.signature.der, t.issuer.der, t.validity.der, t.subject.der,
      t.subjectPublicKeyInfo.der] ++
    optDer t.issuerUniqueID (fun b => .prim (tC 1) (bitContent b)) ++
    optDer t.subjectUniqueID (fun b => .prim (tC 2) (bitContent b)) ++
    optDer t.extensions (fun es => .cons (tC 3) [seqDer (es.map Extension.der)]))

/-- Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } -/
structure Certificate where
  tbsCertificate : TBSCertificate
  signatureAlgorithm : AlgorithmIdentifier
  signatureValue : List Bool
  deriving Repr

def Certificate.der (c : Certificate) : Der :=
  seqDer [c.tbsCertificate.der, c.signatureAlgorithm.der, bitsDer c.signatureValue]

/-- The value constraints of the ASN.1 types that the encoding itself does
not carry: valid OIDs, SIZE (1..MAX) on Extensions, the SET OF order of each
RDN, the time ranges, and DER well-formedness of every TLV (which covers the
open-type contents and string repertoires). -/
def Certificate.Syntax (c : Certificate) : Prop :=
  let t := c.tbsCertificate
  OidValid t.signature.algorithm ∧ OidValid c.signatureAlgorithm.algorithm ∧
  OidValid t.subjectPublicKeyInfo.algorithm.algorithm ∧
  t.issuer.Syntax ∧ t.subject.Syntax ∧
  t.validity.notBefore.Syntax ∧ t.validity.notAfter.Syntax ∧
  (∀ es, t.extensions = some es → es ≠ [] ∧ ∀ e ∈ es, OidValid e.extnID) ∧
  c.der.WF

/-! ## Part 4. Extensions (RFC 5280 4.2, Appendix A.2, implicit tagging) -/

def idCe (n : Nat) : Oid := [2, 5, 29, n]
def idPkix (rest : List Nat) : Oid := [1, 3, 6, 1, 5, 5, 7] ++ rest

def oidAuthorityKeyIdentifier : Oid := idCe 35
def oidSubjectKeyIdentifier : Oid := idCe 14
def oidKeyUsage : Oid := idCe 15
def oidCertificatePolicies : Oid := idCe 32
def oidPolicyMappings : Oid := idCe 33
def oidSubjectAltName : Oid := idCe 17
def oidIssuerAltName : Oid := idCe 18
def oidSubjectDirectoryAttributes : Oid := idCe 9
def oidBasicConstraints : Oid := idCe 19
def oidNameConstraints : Oid := idCe 30
def oidPolicyConstraints : Oid := idCe 36
def oidExtKeyUsage : Oid := idCe 37
def oidCrlDistributionPoints : Oid := idCe 31
def oidInhibitAnyPolicy : Oid := idCe 54
def oidFreshestCrl : Oid := idCe 46
def oidAuthorityInfoAccess : Oid := idPkix [1, 1]
def oidSubjectInfoAccess : Oid := idPkix [1, 11]

/-- anyPolicy (4.2.1.4) -/
def oidAnyPolicy : Oid := [2, 5, 29, 32, 0]
/-- id-qt-cps, id-qt-unotice (4.2.1.4) -/
def oidQtCps : Oid := idPkix [2, 1]
def oidQtUnotice : Oid := idPkix [2, 2]
/-- anyExtendedKeyUsage and id-kp purposes (4.2.1.12) -/
def oidAnyExtendedKeyUsage : Oid := [2, 5, 29, 37, 0]
def oidKpServerAuth : Oid := idPkix [3, 1]
def oidKpClientAuth : Oid := idPkix [3, 2]
def oidKpCodeSigning : Oid := idPkix [3, 3]
def oidKpEmailProtection : Oid := idPkix [3, 4]
def oidKpTimeStamping : Oid := idPkix [3, 8]
def oidKpOcspSigning : Oid := idPkix [3, 9]
/-- Access methods (4.2.2.1, 4.2.2.2) -/
def oidAdOcsp : Oid := idPkix [48, 1]
def oidAdCaIssuers : Oid := idPkix [48, 2]
def oidAdTimeStamping : Oid := idPkix [48, 3]
def oidAdCaRepository : Oid := idPkix [48, 5]

def knownExtensionOids : List Oid :=
  [oidAuthorityKeyIdentifier, oidSubjectKeyIdentifier, oidKeyUsage, oidCertificatePolicies,
   oidPolicyMappings, oidSubjectAltName, oidIssuerAltName, oidSubjectDirectoryAttributes,
   oidBasicConstraints, oidNameConstraints, oidPolicyConstraints, oidExtKeyUsage,
   oidCrlDistributionPoints, oidInhibitAnyPolicy, oidFreshestCrl, oidAuthorityInfoAccess,
   oidSubjectInfoAccess]

/-- "applications conforming to this profile MUST recognize the following
extensions" (4.2). -/
def mustRecognizeOids : List Oid :=
  [oidKeyUsage, oidCertificatePolicies, oidSubjectAltName, oidBasicConstraints,
   oidNameConstraints, oidPolicyConstraints, oidExtKeyUsage, oidInhibitAnyPolicy]

/-- The extensions an implementation recognizes: at least the required
ones, and only ones this spec defines. Which of the others it recognizes is
the implementation's choice (authority and subject key identifier and
policy mappings SHOULD be recognized). -/
structure Recognition where
  oids : List Oid
  required : ∀ o ∈ mustRecognizeOids, o ∈ oids
  defined : ∀ o ∈ oids, o ∈ knownExtensionOids
  /-- The implementation supports the inhibitPolicyMapping field, which
  conforming applications SHOULD (4.2.1.11). -/
  supportsInhibitPolicyMapping : Bool
  /-- "Applications that support the inhibitPolicyMapping field MUST also
  implement support for the policyMappings extension" (4.2.1.11). -/
  inhibitNeedsMappings : supportsInhibitPolicyMapping = true → oidPolicyMappings ∈ oids

/-! ### GeneralName (4.2.1.6) -/

/-- DirectoryString (4.1.2.4): one of five string types, SIZE (1..MAX). -/
def StrKind.isDirectoryString : StrKind → Prop
  | .teletex | .printable | .universal | .utf8 | .bmp => True
  | _ => False

/-- DisplayText (4.2.1.4): IA5String, VisibleString, BMPString or UTF8String. -/
def StrKind.isDisplayText : StrKind → Prop
  | .ia5 | .visible | .bmp | .utf8 => True
  | _ => False

def DirectoryStringSyntax (s : Str) : Prop := s.kind.isDirectoryString ∧ s.SizeIn 1 none

inductive GeneralName where
  /-- [0] OtherName: SEQUENCE { type-id OID, value [0] EXPLICIT ANY } -/
  | otherName (typeId : Oid) (value : Der)
  /-- [1] IA5String -/
  | rfc822Name (s : Bytes)
  /-- [2] IA5String -/
  | dNSName (s : Bytes)
  /-- [3] ORAddress: the components of its SEQUENCE -/
  | x400Address (components : List Der)
  /-- [4] Name; explicit, since Name is a CHOICE -/
  | directoryName (n : DName)
  /-- [5] EDIPartyName: SEQUENCE { nameAssigner [0] DirectoryString OPTIONAL,
  partyName [1] DirectoryString }; the inner tags are explicit (CHOICE) -/
  | ediPartyName (nameAssigner : Option Str) (partyName : Str)
  /-- [6] IA5String -/
  | uniformResourceIdentifier (s : Bytes)
  /-- [7] OCTET STRING -/
  | iPAddress (b : Bytes)
  /-- [8] OBJECT IDENTIFIER -/
  | registeredID (o : Oid)
  deriving Repr

def GeneralName.der : GeneralName → Der
  | .otherName o v => .cons (tC 0) [oidDer o, .cons (tC 0) [v]]
  | .rfc822Name s => .prim (tC 1) s
  | .dNSName s => .prim (tC 2) s
  | .x400Address cs => .cons (tC 3) cs
  | .directoryName n => .cons (tC 4) [n.der]
  | .ediPartyName a p => .cons (tC 5) (optDer a (fun s => .cons (tC 0) [s.der]) ++ [.cons (tC 1) [p.der]])
  | .uniformResourceIdentifier s => .prim (tC 6) s
  | .iPAddress b => .prim (tC 7) b
  | .registeredID o => .prim (tC 8) (oidContent o)

def isIA5 (s : Bytes) : Prop := ∀ c ∈ s.codes, c < 128

def GeneralName.Syntax : GeneralName → Prop
  | .otherName o _ => OidValid o
  | .rfc822Name s => isIA5 s
  | .dNSName s => isIA5 s
  | .x400Address cs => cs ≠ []
  | .directoryName n => n.Syntax
  | .ediPartyName a p => (∀ s, a = some s → DirectoryStringSyntax s) ∧ DirectoryStringSyntax p
  | .uniformResourceIdentifier s => isIA5 s
  | .iPAddress _ => True
  | .registeredID o => OidValid o

/-- GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName -/
def GeneralNamesSyntax (gs : List GeneralName) : Prop := gs ≠ [] ∧ ∀ g ∈ gs, g.Syntax

def generalNamesChildren (gs : List GeneralName) : List Der := gs.map GeneralName.der

/-! ### Extension value types -/

/-- PolicyQualifierInfo (4.2.1.4). `other` is a qualifier whose id is not
id-qt-cps or id-qt-unotice (Appendix A.2 allows augmenting the list). -/
structure NoticeReference where
  organization : Str
  noticeNumbers : List Int
  deriving Repr

inductive PolicyQualifier where
  | cps (uri : Bytes)
  | userNotice (noticeRef : Option NoticeReference) (explicitText : Option Str)
  | other (id : Oid) (qualifier : Der)
  deriving Repr

structure PolicyInformation where
  policyIdentifier : Oid
  policyQualifiers : Option (List PolicyQualifier)
  deriving Repr

structure GeneralSubtree where
  base : GeneralName
  minimum : Nat
  maximum : Option Nat
  deriving Repr

inductive DistributionPointName where
  | fullName (names : List GeneralName)
  | nameRelativeToCRLIssuer (rdn : RDN)
  deriving Repr

structure DistributionPoint where
  distributionPoint : Option DistributionPointName
  reasons : Option (List Bool)
  cRLIssuer : Option (List GeneralName)
  deriving Repr

structure AccessDescription where
  accessMethod : Oid
  accessLocation : GeneralName
  deriving Repr

/-- Attribute (Appendix A.1): SET OF AttributeValue, at least one value. -/
structure Attribute where
  type : Oid
  values : List Der
  deriving Repr

/-- The decoded value of each extension of sections 4.2.1 and 4.2.2. -/
inductive ExtValue where
  | authorityKeyIdentifier (keyIdentifier : Option Bytes) (authorityCertIssuer : Option (List GeneralName))
      (authorityCertSerialNumber : Option Int)
  | subjectKeyIdentifier (keyIdentifier : Bytes)
  /-- Bit i asserted iff `bits[i]` is true; bits 0..8 are digitalSignature,
  nonRepudiation, keyEncipherment, dataEncipherment, keyAgreement,
  keyCertSign, cRLSign, encipherOnly, decipherOnly. -/
  | keyUsage (bits : List Bool)
  | certificatePolicies (policies : List PolicyInformation)
  | policyMappings (pairs : List (Oid × Oid))
  | subjectAltName (names : List GeneralName)
  | issuerAltName (names : List GeneralName)
  | subjectDirectoryAttributes (attrs : List Attribute)
  | basicConstraints (cA : Bool) (pathLenConstraint : Option Nat)
  | nameConstraints (permitted : Option (List GeneralSubtree)) (excluded : Option (List GeneralSubtree))
  | policyConstraints (requireExplicitPolicy : Option Nat) (inhibitPolicyMapping : Option Nat)
  | extKeyUsage (purposes : List Oid)
  | cRLDistributionPoints (points : List DistributionPoint)
  | inhibitAnyPolicy (skipCerts : Nat)
  | freshestCRL (points : List DistributionPoint)
  | authorityInfoAccess (descriptions : List AccessDescription)
  | subjectInfoAccess (descriptions : List AccessDescription)
  deriving Repr

def ExtValue.oid : ExtValue → Oid
  | .authorityKeyIdentifier .. => oidAuthorityKeyIdentifier
  | .subjectKeyIdentifier .. => oidSubjectKeyIdentifier
  | .keyUsage .. => oidKeyUsage
  | .certificatePolicies .. => oidCertificatePolicies
  | .policyMappings .. => oidPolicyMappings
  | .subjectAltName .. => oidSubjectAltName
  | .issuerAltName .. => oidIssuerAltName
  | .subjectDirectoryAttributes .. => oidSubjectDirectoryAttributes
  | .basicConstraints .. => oidBasicConstraints
  | .nameConstraints .. => oidNameConstraints
  | .policyConstraints .. => oidPolicyConstraints
  | .extKeyUsage .. => oidExtKeyUsage
  | .cRLDistributionPoints .. => oidCrlDistributionPoints
  | .inhibitAnyPolicy .. => oidInhibitAnyPolicy
  | .freshestCRL .. => oidFreshestCrl
  | .authorityInfoAccess .. => oidAuthorityInfoAccess
  | .subjectInfoAccess .. => oidSubjectInfoAccess

def NoticeReference.der (n : NoticeReference) : Der :=
  seqDer [n.organization.der, seqDer (n.noticeNumbers.map intDer)]

def PolicyQualifier.der : PolicyQualifier → Der
  | .cps u => seqDer [oidDer oidQtCps, Str.der ⟨.ia5, u⟩]
  | .userNotice r t => seqDer [oidDer oidQtUnotice, seqDer (optDer r NoticeReference.der ++ optDer t Str.der)]
  | .other o q => seqDer [oidDer o, q]

def PolicyInformation.der (p : PolicyInformation) : Der :=
  seqDer ([oidDer p.policyIdentifier] ++ optDer p.policyQualifiers (fun qs => seqDer (qs.map PolicyQualifier.der)))

/-- GeneralSubtree: minimum [0] BaseDistance DEFAULT 0, maximum [1] OPTIONAL. -/
def GeneralSubtree.der (s : GeneralSubtree) : Der :=
  seqDer ([s.base.der] ++ (if s.minimum = 0 then [] else [.prim (tC 0) (intContent s.minimum)]) ++
    optDer s.maximum (fun m => .prim (tC 1) (intContent m)))

def DistributionPointName.der : DistributionPointName → Der
  | .fullName gs => .cons (tC 0) (generalNamesChildren gs)
  | .nameRelativeToCRLIssuer r => .cons (tC 1) (r.map ATV.der)

/-- distributionPoint [0] is explicit (DistributionPointName is a CHOICE). -/
def DistributionPoint.der (d : DistributionPoint) : Der :=
  seqDer (optDer d.distributionPoint (fun n => .cons (tC 0) [n.der]) ++
    optDer d.reasons (fun r => .prim (tC 1) (bitContent r)) ++
    optDer d.cRLIssuer (fun g => .cons (tC 2) (generalNamesChildren g)))

def AccessDescription.der (a : AccessDescription) : Der := seqDer [oidDer a.accessMethod, a.accessLocation.der]

def ExtValue.der : ExtValue → Der
  | .authorityKeyIdentifier k i s =>
    seqDer (optDer k (fun k => .prim (tC 0) k) ++ optDer i (fun g => .cons (tC 1) (generalNamesChildren g)) ++
      optDer s (fun s => .prim (tC 2) (intContent s)))
  | .subjectKeyIdentifier k => octetsDer k
  | .keyUsage bs => bitsDer bs
  | .certificatePolicies ps => seqDer (ps.map PolicyInformation.der)
  | .policyMappings ms => seqDer (ms.map (fun m => seqDer [oidDer m.1, oidDer m.2]))
  | .subjectAltName gs => seqDer (generalNamesChildren gs)
  | .issuerAltName gs => seqDer (generalNamesChildren gs)
  | .subjectDirectoryAttributes as => seqDer (as.map (fun a => seqDer [oidDer a.type, setDer a.values]))
  | .basicConstraints ca pl => seqDer ((if ca then [boolDer true] else []) ++ optDer pl (fun n => intDer n))
  | .nameConstraints p e =>
    seqDer (optDer p (fun ts => .cons (tC 0) (ts.map GeneralSubtree.der)) ++
      optDer e (fun ts => .cons (tC 1) (ts.map GeneralSubtree.der)))
  | .policyConstraints r i =>
    seqDer (optDer r (fun n => .prim (tC 0) (intContent n)) ++ optDer i (fun n => .prim (tC 1) (intContent n)))
  | .extKeyUsage ps => seqDer (ps.map oidDer)
  | .cRLDistributionPoints ds => seqDer (ds.map DistributionPoint.der)
  | .inhibitAnyPolicy n => intDer n
  | .freshestCRL ds => seqDer (ds.map DistributionPoint.der)
  | .authorityInfoAccess as => seqDer (as.map AccessDescription.der)
  | .subjectInfoAccess as => seqDer (as.map AccessDescription.der)

def PolicyQualifier.Syntax : PolicyQualifier → Prop
  | .cps _ => True
  | .userNotice r t =>
    (∀ n, r = some n → n.organization.kind.isDisplayText ∧ n.organization.SizeIn 1 none) ∧
    (∀ s, t = some s → s.kind.isDisplayText ∧ s.SizeIn 1 none)
  | .other o _ => OidValid o ∧ o ≠ oidQtCps ∧ o ≠ oidQtUnotice

def DistributionPoint.Syntax (d : DistributionPoint) : Prop :=
  (∀ n, d.distributionPoint = some n →
    match n with
    | .fullName gs => GeneralNamesSyntax gs
    | .nameRelativeToCRLIssuer r => RDN.Syntax r) ∧
  (∀ r, d.reasons = some r → NoTrailingZero r) ∧
  (∀ gs, d.cRLIssuer = some gs → GeneralNamesSyntax gs)

def AccessDescription.Syntax (a : AccessDescription) : Prop := OidValid a.accessMethod ∧ a.accessLocation.Syntax

def GeneralSubtreesSyntax (ts : List GeneralSubtree) : Prop := ts ≠ [] ∧ ∀ t ∈ ts, t.base.Syntax

/-- Value constraints of each extension type: SIZE (1..MAX), valid OIDs,
named-bit trailing zeros, the SET OF order of attribute values, and the
DisplayText and DirectoryString lower bounds. The DisplayText upper bound of
200 characters is a profile rule (`CertRule.displayTextTooLong`), since
"certificate users SHOULD gracefully handle explicitText with more than 200
characters" (4.2.1.4). -/
def ExtValue.Syntax : ExtValue → Prop
  | .authorityKeyIdentifier _ i _ => ∀ gs, i = some gs → GeneralNamesSyntax gs
  | .subjectKeyIdentifier _ => True
  | .keyUsage bs => NoTrailingZero bs
  | .certificatePolicies ps =>
    ps ≠ [] ∧ ∀ p ∈ ps, OidValid p.policyIdentifier ∧
      ∀ qs, p.policyQualifiers = some qs → qs ≠ [] ∧ ∀ q ∈ qs, q.Syntax
  | .policyMappings ms => ms ≠ [] ∧ ∀ m ∈ ms, OidValid m.1 ∧ OidValid m.2
  | .subjectAltName gs => GeneralNamesSyntax gs
  | .issuerAltName gs => GeneralNamesSyntax gs
  | .subjectDirectoryAttributes as =>
    as ≠ [] ∧ ∀ a ∈ as, OidValid a.type ∧ a.values ≠ [] ∧ SetOfOrdered a.values
  | .basicConstraints _ _ => True
  | .nameConstraints p e =>
    (∀ ts, p = some ts → GeneralSubtreesSyntax ts) ∧ (∀ ts, e = some ts → GeneralSubtreesSyntax ts)
  | .policyConstraints _ _ => True
  | .extKeyUsage ps => ps ≠ [] ∧ ∀ p ∈ ps, OidValid p
  | .cRLDistributionPoints ds => ds ≠ [] ∧ ∀ d ∈ ds, d.Syntax
  | .inhibitAnyPolicy _ => True
  | .freshestCRL ds => ds ≠ [] ∧ ∀ d ∈ ds, d.Syntax
  | .authorityInfoAccess as => as ≠ [] ∧ ∀ a ∈ as, a.Syntax
  | .subjectInfoAccess as => as ≠ [] ∧ ∀ a ∈ as, a.Syntax

/-- `bytes` is the extnValue of extension `oid` carrying `v`. -/
def ExtDecodes (oid : Oid) (bytes : Bytes) (v : ExtValue) : Prop :=
  v.oid = oid ∧ v.Syntax ∧ v.der.WF ∧ v.der.encode = bytes

/-! ### The decoded certificate -/

/-- The meaning of an extension's value: decoded when recognized, otherwise
opaque (only its octets, in `Extension.extnValue`). -/
inductive ExtnContent where
  | known (v : ExtValue)
  | opaque
  deriving Repr

/-- A decoded certificate: every field, plus one content per extension, in
order. -/
structure Parsed where
  cert : Certificate
  contents : List ExtnContent
  deriving Repr

def Parsed.tbs (p : Parsed) : TBSCertificate := p.cert.tbsCertificate

def Parsed.extensions (p : Parsed) : List Extension := p.tbs.extensions.getD []

def Parsed.pairs (p : Parsed) : List (Extension × ExtnContent) := p.extensions.zip p.contents

/-- Contents line up with the extensions: recognized ones decode, the rest
are opaque. -/
def ContentsMatch (R : Recognition) : List Extension → List ExtnContent → Prop
  | [], [] => True
  | e :: es, k :: ks =>
    (if e.extnID ∈ R.oids then ∃ v, k = .known v ∧ ExtDecodes e.extnID e.extnValue v else k = .opaque) ∧
    ContentsMatch R es ks
  | _, _ => False

/-- A decoded certificate that a DER certificate denotes under `R`. -/
def Parsed.Valid (R : Recognition) (p : Parsed) : Prop :=
  p.cert.Syntax ∧ ContentsMatch R p.extensions p.contents

def Parsed.encode (p : Parsed) : Bytes := p.cert.der.encode

/-! ### Lookups used by the rules -/

/-- The certificate carries extension value `v` with criticality `crit`. -/
def Parsed.Has (p : Parsed) (crit : Bool) (v : ExtValue) : Prop :=
  ∃ e, (e, ExtnContent.known v) ∈ p.pairs ∧ e.critical = crit

def Parsed.HasV (p : Parsed) (v : ExtValue) : Prop := ∃ crit, p.Has crit v

def Parsed.HasOid (p : Parsed) (o : Oid) : Prop := ∃ e ∈ p.extensions, e.extnID = o

/-- Some extension with this OID is marked critical. -/
def Parsed.CriticalOid (p : Parsed) (o : Oid) : Prop := ∃ e ∈ p.extensions, e.extnID = o ∧ e.critical = true

def Parsed.isCA (p : Parsed) : Prop := ∃ pl, p.HasV (.basicConstraints true pl)

def Parsed.keyUsagePresent (p : Parsed) : Prop := ∃ bs, p.HasV (.keyUsage bs)

/-- Key usage bit `i` is asserted. -/
def Parsed.keyUsageBit (p : Parsed) (i : Nat) : Prop := ∃ bs, p.HasV (.keyUsage bs) ∧ bs.getD i false = true

def bitKeyCertSign : Nat := 5
def bitCrlSign : Nat := 6

/-- The general names of the subjectAltName and issuerAltName extensions,
the two whose names section 4.2.1.6 constrains ("Issuer alternative name
MUST be encoded as in 4.2.1.6", 4.2.1.7). -/
def Parsed.AltName (p : Parsed) (g : GeneralName) : Prop :=
  ∃ gs, (p.HasV (.subjectAltName gs) ∨ p.HasV (.issuerAltName gs)) ∧ g ∈ gs

def Parsed.Subtree (p : Parsed) (t : GeneralSubtree) : Prop :=
  ∃ pe ex, p.HasV (.nameConstraints pe ex) ∧ ((∃ ts, pe = some ts ∧ t ∈ ts) ∨ (∃ ts, ex = some ts ∧ t ∈ ts))

def Parsed.Policy (p : Parsed) (pi : PolicyInformation) : Prop :=
  ∃ ps, p.HasV (.certificatePolicies ps) ∧ pi ∈ ps

def Parsed.DistPoints (p : Parsed) (ds : List DistributionPoint) : Prop :=
  p.HasV (.cRLDistributionPoints ds) ∨ p.HasV (.freshestCRL ds)

def Parsed.ATVs (p : Parsed) (a : ATV) : Prop :=
  (∃ r ∈ p.tbs.issuer, a ∈ r) ∨ (∃ r ∈ p.tbs.subject, a ∈ r)

/-! ### Naming attributes (4.1.2.4, Appendix A.1) -/

def idAt (n : Nat) : Oid := [2, 5, 4, n]
def oidAtName : Oid := idAt 41
def oidAtSurname : Oid := idAt 4
def oidAtGivenName : Oid := idAt 42
def oidAtInitials : Oid := idAt 43
def oidAtGenerationQualifier : Oid := idAt 44
def oidAtCommonName : Oid := idAt 3
def oidAtLocalityName : Oid := idAt 7
def oidAtStateOrProvinceName : Oid := idAt 8
def oidAtOrganizationName : Oid := idAt 10
def oidAtOrganizationalUnitName : Oid := idAt 11
def oidAtTitle : Oid := idAt 12
def oidAtDnQualifier : Oid := idAt 46
def oidAtCountryName : Oid := idAt 6
def oidAtSerialNumber : Oid := idAt 5
def oidAtPseudonym : Oid := idAt 65
def oidDomainComponent : Oid := [0, 9, 2342, 19200300, 100, 1, 25]
def oidEmailAddress : Oid := [1, 2, 840, 113549, 1, 9, 1]

/-- Upper bounds (Appendix A.1) of the attributes whose value is a
DirectoryString. -/
def directoryStringBound (o : Oid) : Option Nat :=
  if o = oidAtName ∨ o = oidAtSurname ∨ o = oidAtGivenName ∨ o = oidAtInitials ∨
     o = oidAtGenerationQualifier then some 32768          -- ub-name
  else if o = oidAtCommonName then some 64                 -- ub-common-name
  else if o = oidAtLocalityName then some 128              -- ub-locality-name
  else if o = oidAtStateOrProvinceName then some 128       -- ub-state-name
  else if o = oidAtOrganizationName then some 64           -- ub-organization-name
  else if o = oidAtOrganizationalUnitName then some 64     -- ub-organizational-unit-name
  else if o = oidAtTitle then some 64                      -- ub-title
  else if o = oidAtPseudonym then some 128                 -- ub-pseudonym
  else none

/-- The value has the syntax Appendix A.1 gives its attribute type. Types
outside the list are unconstrained (ANY). -/
def AttributeValueOk (type : Oid) (v : Der) : Prop :=
  (∀ ub, directoryStringBound type = some ub →
    ∃ s : Str, v = s.der ∧ s.kind.isDirectoryString ∧ s.SizeIn 1 (some ub)) ∧
  (type = oidAtCountryName → ∃ c, v = Str.der ⟨.printable, c⟩ ∧ Str.SizeIn ⟨.printable, c⟩ 2 (some 2)) ∧
  (type = oidAtSerialNumber → ∃ c, v = Str.der ⟨.printable, c⟩ ∧ Str.SizeIn ⟨.printable, c⟩ 1 (some 64)) ∧
  (type = oidAtDnQualifier → ∃ c, v = Str.der ⟨.printable, c⟩) ∧
  (type = oidDomainComponent → ∃ c, v = Str.der ⟨.ia5, c⟩) ∧
  (type = oidEmailAddress → ∃ c, v = Str.der ⟨.ia5, c⟩ ∧ Str.SizeIn ⟨.ia5, c⟩ 1 (some 255))

/-! ### IP address constraint shape (4.2.1.10) -/

def octetBits (b : Nat) : List Bool := (List.range 8).reverse.map (fun i => b / 2 ^ i % 2 = 1)

/-- A CIDR mask: ones, then zeros (RFC 4632). -/
def PrefixMask (m : Bytes) : Prop :=
  ∃ k, m.codes.flatMap octetBits = List.replicate k true ++ List.replicate (8 * m.length - k) false

/-! ## Part 5. The rules of sections 4.1 and 4.2 -/

/-- Each MUST or MUST NOT of sections 4.1 and 4.2 that can be checked from
the certificate alone. A conforming CA never issues a certificate that
breaks one; a parser may reject one that does. -/
inductive CertRule where
  /-- 4.1.1.2, 4.1.2.3: signatureAlgorithm MUST equal tbsCertificate.signature. -/
  | signatureAlgorithmMismatch
  /-- 4.1.2.2: the serial number MUST be a positive integer. -/
  | serialNotPositive
  /-- 4.1.2.2: CAs MUST NOT use serialNumber values longer than 20 octets. -/
  | serialTooLong
  /-- 4.1.2.4: the issuer field MUST contain a non-empty DN. -/
  | issuerEmpty
  /-- 4.1.2.5: dates through 2049 MUST be UTCTime. -/
  | validityNotUtcBefore2050
  /-- 4.1.2.5.2: GeneralizedTime MUST NOT include fractional seconds. -/
  | fractionalSeconds
  /-- 4.1.2.6, 4.2.1.6: an empty subject requires a critical subjectAltName. -/
  | emptySubjectWithoutCriticalSan
  /-- 4.1.2.6: a CA (basic constraints cA TRUE) has a non-empty subject. -/
  | caSubjectEmpty
  /-- 4.1.2.6: a CRL issuer (key usage cRLSign) has a non-empty subject. -/
  | crlIssuerSubjectEmpty
  /-- 4.1.2.8, 4.1 (ASN.1 comments): unique identifiers MUST NOT appear in v1. -/
  | uniqueIdentifierInV1
  /-- 4.1.2.8: CAs MUST NOT generate certificates with unique identifiers. -/
  | uniqueIdentifierPresent
  /-- 4.1.2.1, 4.1.2.9: extensions appear only in v3. -/
  | extensionsNotV3
  /-- 4.2: a certificate MUST NOT include more than one instance of an extension. -/
  | duplicateExtension
  /-- 4.2.1.1: authority key identifier MUST be non-critical. -/
  | authorityKeyIdentifierCritical
  /-- Appendix A.2: authorityCertIssuer and authorityCertSerialNumber MUST both
  be present or both be absent. -/
  | authorityCertIssuerSerialUnpaired
  /-- 4.2.1.2: subject key identifier MUST be non-critical. -/
  | subjectKeyIdentifierCritical
  /-- 4.2.1.2: it MUST appear in all CA certificates (cA TRUE). -/
  | caWithoutSubjectKeyIdentifier
  /-- 4.2.1.3: at least one key usage bit MUST be set. -/
  | keyUsageEmpty
  /-- 4.2.1.3, 4.2.1.9: keyCertSign requires basic constraints cA TRUE. -/
  | keyCertSignWithoutCA
  /-- 4.2.1.9: a certificate whose key verifies certificate signatures
  (keyCertSign asserted) MUST mark basic constraints critical. -/
  | certSignerBasicConstraintsNotCritical
  /-- 4.2.1.9: pathLenConstraint only with cA TRUE and keyCertSign asserted. -/
  | pathLenWithoutCertSign
  /-- 4.2.1.4: a policy OID MUST NOT appear more than once. -/
  | duplicatePolicy
  /-- 4.2.1.4: qualifiers on anyPolicy are limited to CPS pointer and user notice. -/
  | anyPolicyOtherQualifier
  /-- 4.2.1.4: explicitText MUST NOT be VisibleString or BMPString. -/
  | explicitTextEncoding
  /-- 4.2.1.4: DisplayText is at most 200 characters (SIZE (1..200)). -/
  | displayTextTooLong
  /-- 4.2.1.5: policies MUST NOT be mapped to or from anyPolicy. -/
  | policyMappingAnyPolicy
  /-- 4.2.1.6, 4.2.1.7: alternative names MUST NOT contain empty GeneralName fields. -/
  | altNameEmpty
  /-- 4.2.1.6: iPAddress is exactly 4 (IPv4) or 16 (IPv6) octets. -/
  | altNameIPAddressLength
  /-- 4.2.1.6: dNSName in preferred name syntax, and not " ". -/
  | altNameDnsSyntax
  /-- 4.2.1.6: rfc822Name is a Mailbox (RFC 2821 4.1.2). -/
  | altNameRfc822Syntax
  /-- 4.2.1.6: URI is an absolute RFC 3986 URI, scheme and scheme-specific part,
  FQDN or IP host when there is an authority. -/
  | altNameUriSyntax
  /-- 4.2.1.6 (via 4.1.2.4 and Appendix A.1): attribute values have their
  type's syntax; also in issuer and subject. -/
  | attributeValueSyntax
  /-- 4.2.1.8: subject directory attributes MUST be non-critical. -/
  | subjectDirectoryAttributesCritical
  /-- 4.2.1.10: name constraints only in a CA certificate. -/
  | nameConstraintsNotCA
  /-- 4.2.1.10: name constraints MUST be critical. -/
  | nameConstraintsNotCritical
  /-- 4.2.1.10: permittedSubtrees or excludedSubtrees MUST be present. -/
  | nameConstraintsEmpty
  /-- 4.2.1.10: minimum MUST be zero. -/
  | subtreeMinimumNonZero
  /-- 4.2.1.10: maximum MUST be absent. -/
  | subtreeMaximumPresent
  /-- 4.2.1.10: an iPAddress constraint is 8 (IPv4) or 32 (IPv6) octets, CIDR style. -/
  | subtreeIPAddressForm
  /-- 4.2.1.10: a URI constraint MUST be a fully qualified domain name (host) or
  a domain (leading period). -/
  | subtreeUriForm
  /-- 4.2.1.11: requireExplicitPolicy or inhibitPolicyMapping MUST be present. -/
  | policyConstraintsEmpty
  /-- 4.2.1.11: policy constraints MUST be critical. -/
  | policyConstraintsNotCritical
  /-- 4.2.1.13, 4.2.1.15: a distribution point MUST NOT consist of only reasons. -/
  | distributionPointOnlyReasons
  /-- 4.2.1.13: cRLIssuer MUST only contain a distinguished name. -/
  | crlIssuerNotDirectoryName
  /-- 4.2.1.13: nameRelativeToCRLIssuer MUST NOT be used when cRLIssuer holds
  more than one distinguished name. -/
  | relativeNameWithSeveralCrlIssuers
  /-- 4.2.1.13: at least one distribution point covers all reasons. -/
  | noDistributionPointForAllReasons
  /-- 4.2.1.14: inhibit anyPolicy MUST be critical. -/
  | inhibitAnyPolicyNotCritical
  /-- 4.2.1.15: freshest CRL MUST be non-critical. -/
  | freshestCrlCritical
  /-- 4.2.2.1: authority information access MUST be non-critical. -/
  | authorityInfoAccessCritical
  /-- 4.2.2.2: subject information access MUST be non-critical. -/
  | subjectInfoAccessCritical
  deriving DecidableEq, Repr

/-- The general names a rule about empty fields looks at. -/
def GeneralName.Empty : GeneralName → Prop
  | .rfc822Name s | .dNSName s | .uniformResourceIdentifier s | .iPAddress s => s = []
  | .directoryName n => n = []
  | _ => False

/-- The reasons ReasonFlags names, bits 1..8 (4.2.1.13). -/
def CoversAllReasons (d : DistributionPoint) : Prop :=
  d.reasons = none ∨ ∃ r, d.reasons = some r ∧ ∀ i, 1 ≤ i → i ≤ 8 → r.getD i false = true

def Parsed.Violates (p : Parsed) : CertRule → Prop
  | .signatureAlgorithmMismatch =>
    p.cert.signatureAlgorithm.der.encode ≠ p.tbs.signature.der.encode
  | .serialNotPositive => p.tbs.serialNumber ≤ 0
  | .serialTooLong => (intContent p.tbs.serialNumber).length > 20
  | .issuerEmpty => p.tbs.issuer = []
  | .validityNotUtcBefore2050 =>
    ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], ∃ d, t = .gen d ∧ d.year ≤ 2049
  | .fractionalSeconds =>
    ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], t.dateTime.frac ≠ []
  | .emptySubjectWithoutCriticalSan =>
    p.tbs.subject = [] ∧ ¬ ∃ gs, p.Has true (.subjectAltName gs)
  | .caSubjectEmpty => p.isCA ∧ p.tbs.subject = []
  | .crlIssuerSubjectEmpty => p.keyUsageBit bitCrlSign ∧ p.tbs.subject = []
  | .uniqueIdentifierInV1 =>
    (p.tbs.issuerUniqueID.isSome ∨ p.tbs.subjectUniqueID.isSome) ∧ p.tbs.version = 0
  | .uniqueIdentifierPresent => p.tbs.issuerUniqueID.isSome ∨ p.tbs.subjectUniqueID.isSome
  | .extensionsNotV3 => p.tbs.extensions.isSome ∧ p.tbs.version ≠ 2
  | .duplicateExtension =>
    ∃ i j : Nat, i < j ∧ ∃ a b : Extension, p.extensions[i]? = some a ∧ p.extensions[j]? = some b ∧ a.extnID = b.extnID
  | .authorityKeyIdentifierCritical => p.CriticalOid oidAuthorityKeyIdentifier
  | .authorityCertIssuerSerialUnpaired =>
    ∃ k i s, p.HasV (.authorityKeyIdentifier k i s) ∧ i.isSome ≠ s.isSome
  | .subjectKeyIdentifierCritical => p.CriticalOid oidSubjectKeyIdentifier
  | .caWithoutSubjectKeyIdentifier => p.isCA ∧ ¬ p.HasOid oidSubjectKeyIdentifier
  | .keyUsageEmpty => p.HasV (.keyUsage []) ∨ ∃ bs, p.HasV (.keyUsage bs) ∧ ∀ b ∈ bs, b = false
  | .keyCertSignWithoutCA => p.keyUsageBit bitKeyCertSign ∧ ¬ p.isCA
  | .certSignerBasicConstraintsNotCritical =>
    p.keyUsageBit bitKeyCertSign ∧ ¬ ∃ pl, p.Has true (.basicConstraints true pl)
  | .pathLenWithoutCertSign =>
    (∃ ca n, p.HasV (.basicConstraints ca (some n))) ∧ ¬ (p.isCA ∧ p.keyUsageBit bitKeyCertSign)
  | .duplicatePolicy =>
    ∃ ps, p.HasV (.certificatePolicies ps) ∧
      ∃ i j : Nat, i < j ∧ ∃ a b : PolicyInformation, ps[i]? = some a ∧ ps[j]? = some b ∧ a.policyIdentifier = b.policyIdentifier
  | .anyPolicyOtherQualifier =>
    ∃ pi qs o q, p.Policy pi ∧ pi.policyIdentifier = oidAnyPolicy ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.other o q ∈ qs
  | .explicitTextEncoding =>
    ∃ pi qs r s, p.Policy pi ∧ pi.policyQualifiers = some qs ∧ PolicyQualifier.userNotice r (some s) ∈ qs ∧
      (s.kind = .visible ∨ s.kind = .bmp)
  | .displayTextTooLong =>
    ∃ pi qs r t, p.Policy pi ∧ pi.policyQualifiers = some qs ∧ PolicyQualifier.userNotice r t ∈ qs ∧
      ((∃ s, t = some s ∧ ¬ s.SizeIn 1 (some 200)) ∨
       (∃ n, r = some n ∧ ¬ n.organization.SizeIn 1 (some 200)))
  | .policyMappingAnyPolicy =>
    ∃ ms, p.HasV (.policyMappings ms) ∧ ∃ m ∈ ms, m.1 = oidAnyPolicy ∨ m.2 = oidAnyPolicy
  | .altNameEmpty => ∃ g, p.AltName g ∧ g.Empty
  | .altNameIPAddressLength => ∃ b, p.AltName (.iPAddress b) ∧ b.length ≠ 4 ∧ b.length ≠ 16
  | .altNameDnsSyntax =>
    ∃ s, p.AltName (.dNSName s) ∧ ¬ ((DnsPreferred s.codes ∧ s.codes ≠ [32]) ∨ DnsWildcard s.codes)
  | .altNameRfc822Syntax => ∃ s, p.AltName (.rfc822Name s) ∧ ¬ Mailbox s.codes
  | .altNameUriSyntax => ∃ s, p.AltName (.uniformResourceIdentifier s) ∧ ¬ Uri5280 s.codes
  | .attributeValueSyntax =>
    (∃ a, p.ATVs a ∧ ¬ AttributeValueOk a.type a.value) ∨
    (∃ n r a, p.AltName (.directoryName n) ∧ r ∈ n ∧ a ∈ r ∧ ¬ AttributeValueOk a.type a.value)
  | .subjectDirectoryAttributesCritical => p.CriticalOid oidSubjectDirectoryAttributes
  | .nameConstraintsNotCA => p.HasOid oidNameConstraints ∧ ¬ p.isCA
  | .nameConstraintsNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidNameConstraints ∧ e.critical = false
  | .nameConstraintsEmpty => p.HasV (.nameConstraints none none)
  | .subtreeMinimumNonZero => ∃ t, p.Subtree t ∧ t.minimum ≠ 0
  | .subtreeMaximumPresent => ∃ t, p.Subtree t ∧ t.maximum.isSome
  | .subtreeIPAddressForm =>
    ∃ t b, p.Subtree t ∧ t.base = .iPAddress b ∧
      ¬ ((b.length = 8 ∨ b.length = 32) ∧ PrefixMask (b.drop (b.length / 2)))
  | .subtreeUriForm =>
    ∃ t s, p.Subtree t ∧ t.base = .uniformResourceIdentifier s ∧
      ¬ (DnsSubdomain s.codes ∨ ∃ r, s.codes = 46 :: r ∧ DnsSubdomain r)
  | .policyConstraintsEmpty => p.HasV (.policyConstraints none none)
  | .policyConstraintsNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidPolicyConstraints ∧ e.critical = false
  | .distributionPointOnlyReasons =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = none ∧ d.cRLIssuer = none
  | .crlIssuerNotDirectoryName =>
    ∃ ds d gs g, p.DistPoints ds ∧ d ∈ ds ∧ d.cRLIssuer = some gs ∧ g ∈ gs ∧
      ¬ ∃ n, g = .directoryName n
  | .relativeNameWithSeveralCrlIssuers =>
    ∃ ds d r gs, p.DistPoints ds ∧ d ∈ ds ∧ d.distributionPoint = some (.nameRelativeToCRLIssuer r) ∧
      d.cRLIssuer = some gs ∧ 1 < (gs.filter (fun g => match g with | .directoryName _ => true | _ => false)).length
  | .noDistributionPointForAllReasons => ∃ ds, p.DistPoints ds ∧ ¬ ∃ d ∈ ds, CoversAllReasons d
  | .inhibitAnyPolicyNotCritical =>
    ∃ e ∈ p.extensions, e.extnID = oidInhibitAnyPolicy ∧ e.critical = false
  | .freshestCrlCritical => p.CriticalOid oidFreshestCrl
  | .authorityInfoAccessCritical => p.CriticalOid oidAuthorityInfoAccess
  | .subjectInfoAccessCritical => p.CriticalOid oidSubjectInfoAccess

/-- Forms the RFC lets an application refuse although no MUST forbids them. -/
inductive Choice where
  /-- 4.1.2.1: "Implementations SHOULD be prepared to accept any version
  certificate"; only v3 MUST be recognized. A version other than v1, v2, v3. -/
  | unknownVersion
  /-- A validity time with second 60 (ISO 8601 leap second). -/
  | leapSecond
  /-- 4.2.1.6: wildcard semantics are left to applications. -/
  | wildcardDnsName
  /-- 4.2.1.4: qualifiers other than CPS pointer and user notice are
  discouraged ("strongly recommends"); Appendix A.2 lets the list grow. -/
  | otherPolicyQualifier
  /-- 4.2: extnValue "contains the DER encoding of an ASN.1 value"; an
  unrecognized extension whose octets are not one DER value. -/
  | opaqueNotDer
  deriving DecidableEq, Repr

def Parsed.Uses (p : Parsed) : Choice → Prop
  | .unknownVersion => p.tbs.version ≠ 0 ∧ p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .leapSecond => ∃ t ∈ [p.tbs.validity.notBefore, p.tbs.validity.notAfter], t.dateTime.second = 60
  | .wildcardDnsName => ∃ s, p.AltName (.dNSName s) ∧ DnsWildcard s.codes
  | .otherPolicyQualifier => ∃ pi qs o q, p.Policy pi ∧ pi.policyQualifiers = some qs ∧ PolicyQualifier.other o q ∈ qs
  | .opaqueNotDer => ∃ e, (e, ExtnContent.opaque) ∈ p.pairs ∧ ¬ IsDerValue e.extnValue

/-- Section 4.2: "A certificate-using system MUST reject the certificate if
it encounters a critical extension it does not recognize or a critical
extension that contains information that it cannot process." -/
inductive MandatoryReject where
  /-- A critical extension that is not recognized. -/
  | unrecognizedCritical (oid : Oid)
  /-- A critical certificate policies extension carrying a qualifier this
  profile does not define: "If this extension is critical, the path
  validation software MUST be able to interpret this extension (including
  the optional qualifier), or MUST reject the certificate" (4.2.1.4). -/
  | uninterpretableCriticalPolicyQualifier
  /-- "If the policyConstraints extension is marked as critical and the
  inhibitPolicyMapping field is present, applications that do not implement
  support for the inhibitPolicyMapping field MUST reject the certificate"
  (4.2.1.11). -/
  | unsupportedInhibitPolicyMapping
  deriving Repr

def Parsed.Must (R : Recognition) (p : Parsed) : MandatoryReject → Prop
  | .unrecognizedCritical o => ∃ e, (e, ExtnContent.opaque) ∈ p.pairs ∧ e.extnID = o ∧ e.critical = true
  | .uninterpretableCriticalPolicyQualifier =>
    ∃ ps pi qs o q, p.Has true (.certificatePolicies ps) ∧ pi ∈ ps ∧ pi.policyQualifiers = some qs ∧
      PolicyQualifier.other o q ∈ qs
  | .unsupportedInhibitPolicyMapping =>
    R.supportsInhibitPolicyMapping = false ∧ ∃ r n, p.Has true (.policyConstraints r (some n))

/-! ### Rules only the issuer can check -/

/-- The transport behind an access location (4.2.2.1, 4.2.2.2). -/
inductive AccessTransport where
  | http
  | ftp
  | ldap
  | email
  | other
  deriving DecidableEq, Repr

/-- Facts the issuer knows that are not in the certificate. -/
structure IssuanceContext where
  /-- The certificate is self-signed (signed with its own subject key). -/
  selfSigned : Bool
  /-- The subject key will verify signatures on certificates. -/
  signsCertificates : Bool
  /-- The subject key will verify signatures on CRLs. -/
  signsCrls : Bool
  /-- The attribute keeps a legacy TeletexString, BMPString or UniversalString
  encoding under the exceptions of 4.1.2.4 and 4.1.2.6 (c). -/
  legacyEncoding : ATV → Prop
  /-- The CRL behind this distribution point is issued by the certificate issuer. -/
  crlIssuedByCertIssuer : DistributionPoint → Prop
  /-- The cRLIssuer DN corresponds to an X.500 or LDAP directory entry where
  the CRL is located. -/
  crlIssuerIsDirectoryEntry : DistributionPoint → Prop
  /-- How the information or service behind an access description is reached. -/
  accessVia : AccessDescription → AccessTransport

inductive IssuanceRule where
  /-- 4.2.1.1: keyIdentifier MUST be included except in self-signed certificates. -/
  | authorityKeyIdentifierMissing
  /-- 4.1.2.4, 4.1.2.6, 4.2.1.6: DirectoryString attributes MUST be
  PrintableString or UTF8String outside the legacy exceptions. -/
  | directoryStringEncoding
  /-- 4.2.1.3: keys that verify certificate or CRL signatures carry key usage. -/
  | signerWithoutKeyUsage
  /-- 4.2.1.3: such a key MUST NOT be used unless keyCertSign or cRLSign is set. -/
  | signerKeyUsageBit
  /-- 4.2.1.9: a key that verifies certificate signatures needs critical
  basic constraints with cA TRUE. -/
  | certSignerWithoutBasicConstraints
  /-- 4.1.2.1: the version is v1, v2 or v3. -/
  | versionUndefined
  /-- 4.2: each extnValue contains the DER encoding of an ASN.1 value. -/
  | extensionValueNotDer
  /-- 4.2.1.13: if the certificate issuer is the CRL issuer, cRLIssuer is
  omitted and distributionPoint included; otherwise cRLIssuer is present. -/
  | crlIssuerField
  /-- 4.2.1.13: a cRLIssuer that is not a directory entry needs distributionPoint. -/
  | crlIssuerWithoutDistributionPoint
  /-- 4.1.2.6: new certificates with email addresses MUST use rfc822Name in
  subjectAltName (the emailAddress attribute may appear in addition). -/
  | emailAddressNotInAltName
  /-- 4.2.2.1, 4.2.2.2: for id-ad-caIssuers, id-ad-caRepository and
  id-ad-timeStamping reached over HTTP or FTP the accessLocation MUST be a
  uniformResourceIdentifier; for id-ad-timeStamping reached by e-mail it
  MUST be an rfc822Name. -/
  | accessLocationForm
  deriving DecidableEq, Repr

def GeneralName.isUri : GeneralName → Prop
  | .uniformResourceIdentifier _ => True
  | _ => False

def GeneralName.isRfc822 : GeneralName → Prop
  | .rfc822Name _ => True
  | _ => False

def Parsed.ViolatesIssuance (ctx : IssuanceContext) (p : Parsed) : IssuanceRule → Prop
  | .authorityKeyIdentifierMissing =>
    ctx.selfSigned = false ∧ ¬ ∃ k i s, p.HasV (.authorityKeyIdentifier (some k) i s)
  | .directoryStringEncoding =>
    ∃ (a : ATV) (s : Str), (p.ATVs a ∨ ∃ n r, p.AltName (.directoryName n) ∧ r ∈ n ∧ a ∈ r) ∧
      (directoryStringBound a.type).isSome ∧ a.value = s.der ∧
      s.kind ≠ .printable ∧ s.kind ≠ .utf8 ∧ ¬ ctx.legacyEncoding a
  | .signerWithoutKeyUsage =>
    (ctx.signsCertificates = true ∨ ctx.signsCrls = true) ∧ ¬ p.keyUsagePresent
  | .signerKeyUsageBit =>
    (ctx.signsCertificates = true ∧ ¬ p.keyUsageBit bitKeyCertSign) ∨
    (ctx.signsCrls = true ∧ ¬ p.keyUsageBit bitCrlSign)
  | .certSignerWithoutBasicConstraints =>
    ctx.signsCertificates = true ∧ ¬ ∃ pl, p.Has true (.basicConstraints true pl)
  | .versionUndefined => p.tbs.version ≠ 0 ∧ p.tbs.version ≠ 1 ∧ p.tbs.version ≠ 2
  | .extensionValueNotDer => ∃ e ∈ p.extensions, ¬ IsDerValue e.extnValue
  | .crlIssuerField =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧
      ((ctx.crlIssuedByCertIssuer d ∧ (d.cRLIssuer.isSome ∨ d.distributionPoint.isNone)) ∨
       (¬ ctx.crlIssuedByCertIssuer d ∧ d.cRLIssuer.isNone))
  | .crlIssuerWithoutDistributionPoint =>
    ∃ ds d, p.DistPoints ds ∧ d ∈ ds ∧ d.cRLIssuer.isSome ∧ ¬ ctx.crlIssuerIsDirectoryEntry d ∧
      d.distributionPoint.isNone
  | .emailAddressNotInAltName =>
    ∃ r ∈ p.tbs.subject, ∃ a ∈ r, ∃ c, a.type = oidEmailAddress ∧ a.value = Str.der ⟨.ia5, c⟩ ∧
      ¬ ∃ gs, p.HasV (.subjectAltName gs) ∧ GeneralName.rfc822Name c ∈ gs
  | .accessLocationForm =>
    ∃ ads a, (p.HasV (.authorityInfoAccess ads) ∨ p.HasV (.subjectInfoAccess ads)) ∧ a ∈ ads ∧
      (((a.accessMethod = oidAdCaIssuers ∨ a.accessMethod = oidAdCaRepository ∨
          a.accessMethod = oidAdTimeStamping) ∧
        (ctx.accessVia a = .http ∨ ctx.accessVia a = .ftp) ∧ ¬ a.accessLocation.isUri) ∨
       (a.accessMethod = oidAdTimeStamping ∧ ctx.accessVia a = .email ∧ ¬ a.accessLocation.isRfc822))

/-! ### Usage restrictions on the certified key (4.2.1.3, 4.2.1.9, 4.2.1.12) -/

/-- The certified key may verify certificate signatures only if: in a v3
certificate basic constraints is present with cA TRUE (4.2.1.9); when key
usage is present, keyCertSign is set (4.2.1.3). -/
def MayVerifyCertSignatures (p : Parsed) : Prop :=
  (p.tbs.version = 2 → p.isCA) ∧ (p.keyUsagePresent → p.keyUsageBit bitKeyCertSign)

/-- When key usage is present the key verifies CRL signatures only with
cRLSign set (4.2.1.3). -/
def MayVerifyCrlSignatures (p : Parsed) : Prop :=
  p.keyUsagePresent → p.keyUsageBit bitCrlSign

/-- 4.2.1.12: with extended key usage present the certificate MUST only be
used for an indicated purpose. A purpose that is neither listed nor covered
by anyExtendedKeyUsage must be refused. -/
def PurposeMustBeRefused (p : Parsed) (purpose : Oid) : Prop :=
  ∃ ps, p.HasV (.extKeyUsage ps) ∧ purpose ∉ ps ∧ oidAnyExtendedKeyUsage ∉ ps

/-- 4.2.1.12: an application that requires its purpose MAY refuse a
certificate that has anyExtendedKeyUsage but not that purpose. -/
def PurposeMayBeRefused (p : Parsed) (purpose : Oid) : Prop :=
  PurposeMustBeRefused p purpose ∨ ∃ ps, p.HasV (.extKeyUsage ps) ∧ purpose ∉ ps

/-! ## Part 6. Parser and encoder contracts -/

inductive Rejection where
  /-- Not the DER encoding of a Certificate. -/
  | notDer
  /-- A recognized extension whose value is not the DER encoding of its type. -/
  | malformedExtension (oid : Oid)
  | mandatory (m : MandatoryReject)
  | rule (r : CertRule)
  | choice (c : Choice)
  deriving Repr

/-- The input is the encoding of the certificate `c`. -/
def Denotes (input : Bytes) (c : Certificate) : Prop := c.Syntax ∧ c.der.encode = input

/-- When a rejection is allowed. -/
def Justified (R : Recognition) (input : Bytes) : Rejection → Prop
  | .notDer => ¬ ∃ c, Denotes input c
  | .malformedExtension o =>
    ∃ c, Denotes input c ∧ o ∈ R.oids ∧
      ∃ e ∈ c.tbsCertificate.extensions.getD [], e.extnID = o ∧ ¬ ∃ v, ExtDecodes o e.extnValue v
  | .mandatory m => ∃ p : Parsed, p.Valid R ∧ p.encode = input ∧ p.Must R m
  | .rule r => ∃ p : Parsed, p.Valid R ∧ p.encode = input ∧ p.Violates r
  | .choice ch => ∃ p : Parsed, p.Valid R ∧ p.encode = input ∧ p.Uses ch

/-- A certificate parser for recognition set `R`:

* every accepted input is the DER encoding of the returned value, which is
  valid and triggers no mandatory rejection;
* every rejection is justified;
* every certificate that is valid, triggers no mandatory rejection, breaks
  no rule and uses no refusable form is accepted with exactly its value. -/
def ParserSpec (R : Recognition) (parse : Bytes → Except Rejection Parsed) : Prop :=
  (∀ input p, parse input = .ok p → p.Valid R ∧ p.encode = input ∧ ∀ m, ¬ p.Must R m) ∧
  (∀ input r, parse input = .error r → Justified R input r) ∧
  (∀ p, p.Valid R → (∀ m, ¬ p.Must R m) → (∀ r, ¬ p.Violates r) → (∀ ch, ¬ p.Uses ch) →
    parse p.encode = .ok p)

/-- An encoder for recognition set `R` produces exactly the DER encoding of
every valid value and nothing for an invalid one. -/
def EncoderSpec (R : Recognition) (encode : Parsed → Option Bytes) : Prop :=
  ∀ p, (encode p = some p.encode ↔ p.Valid R) ∧ (∀ b, encode p = some b → b = p.encode)

/-- A certificate a conforming CA may issue: valid, breaking no MUST of
sections 4.1 and 4.2, with every extension value a DER value. The choices
(wildcards, leap seconds, other qualifiers) remain open to the issuer
except where an issuance rule closes them. -/
def Conforming (R : Recognition) (ctx : IssuanceContext) (p : Parsed) : Prop :=
  p.Valid R ∧ (∀ r, ¬ p.Violates r) ∧ (∀ r, ¬ p.ViolatesIssuance ctx r)

end

end X509Spec
