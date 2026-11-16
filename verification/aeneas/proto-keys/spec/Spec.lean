/-
# Private key formats: the specification

Written from the RFC text alone. It imports no translation and says nothing
about any implementation; it is the yardstick an implementation is judged by.

Sources:
* RFC 5208: PKCS #8 PrivateKeyInfo (Section 5) and EncryptedPrivateKeyInfo
  (Section 6).
* RFC 5958: Asymmetric Key Packages: OneAsymmetricKey (Section 2, which
  renames and extends PrivateKeyInfo), AsymmetricKeyPackage (Section 2),
  EncryptedPrivateKeyInfo (Section 3), encoding rules (Sections 2, 3, 7.1),
  ASN.1 module (Appendix A, `DEFINITIONS IMPLICIT TAGS`).
* RFC 5915: ECPrivateKey (Section 3) and its encoding rules (Section 4).
* RFC 8017 Appendix A.1: rsaEncryption, RSAPublicKey (A.1.1) and
  RSAPrivateKey (A.1.2), with the meaning of every field from Section 3.
* RFC 8410: X25519, X448, Ed25519 and Ed448 identifiers (Section 3) and the
  private key format (Section 7, CurvePrivateKey).
* Referenced by those for the parts they delegate: RFC 5480 Sections 2.1.1,
  2.1.1.1, 2.1.2 and 2.2 (EC algorithm identifiers, named curves, ECPoint),
  RFC 5911 (the `Attribute` type RFC 5958 imports), ITU-T X.690 (BER and
  DER), RFC 7748 Sections 5 and 6 and RFC 8032 Sections 5.1.5 and 5.2.5 (key
  lengths for the four curve25519/curve448 algorithms), SEC 1 Section 2.3.3
  (ECPoint lengths, via RFC 5480 Section 2.2).

## Scope

The formats a Fictionet TLS or SSH stack reads and writes for its keys:

1. OneAsymmetricKey / PrivateKeyInfo, version v1 and v2, for these
   algorithms: rsaEncryption; id-ecPublicKey, id-ecDH and id-ecMQV on the
   named curves secp256r1, secp384r1 and secp521r1; id-X25519, id-X448,
   id-Ed25519 and id-Ed448. Any other algorithm is decoded as opaque key
   material or rejected (both are allowed, see `OakMay`).
2. AsymmetricKeyPackage.
3. EncryptedPrivateKeyInfo (the outer syntax; see what is left out below).
4. ECPrivateKey on its own (RFC 5915 Section 4, the ".der" storage format)
   and inside PrivateKeyInfo.
5. RSAPrivateKey on its own and inside PrivateKeyInfo.
6. RSAPublicKey on its own and inside the publicKey field of
   OneAsymmetricKey.

Encoding rules: both DER and BER are specified (`Rules`). RFC 5958 Sections 2
and 3: generators SHOULD use DER and receivers MUST support BER. RFC 5958
Section 7.1: an application/pkcs8 object MUST be DER. RFC 5915 Section 4:
generators SHOULD use DER, receivers SHOULD handle BER and DER. A decoder is
judged against the rules it claims (`Format.Decoder r`). The privateKey OCTET
STRING content and the publicKey BIT STRING content are read with the same
rules as the outer structure (interpretation: RFC 5958 states one rule set
for the whole object).

## Errors

These RFCs define no error codes. `Error` names one code per rule, and for
each input the spec gives the set of codes a decoder may report: the MUST
rules the input breaks (`Format.must`), and the checks the RFCs leave to the
implementation (`Format.may`). A decoder that rejects must report a code from
those sets; it may pick any of them when several rules are broken.

## Left out, with reasons

* The private-key and key-encryption algorithms beyond the list above
  (DSA, Diffie-Hellman, the other twelve curves of RFC 5480 Section 2.1.1.1,
  secp256k1, explicit curve parameters). Reason: a stock TLS 1.3 or SSH
  client or server does not use them; RFC 5480 forbids explicit curve
  parameters (implicitCurve and specifiedCurve MUST NOT be used), which the
  spec does state (`.algorithmParameters`). A decoder must reject such keys
  or return them as opaque material (`KeyMaterial.other`) where the RFC
  allows an unknown algorithm.
* Decryption of EncryptedPrivateKeyInfo. Reason: the key-encryption
  algorithms (PBES2 and others) are defined in RFC 8018 and RFC 7292, not in
  these RFCs; RFC 5208 and 5958 leave KeyEncryptionAlgorithms as an open set.
  The spec takes a decryption function as a parameter (`Decryption`) and
  states what the plaintext must be.
* The derivation of a public key from a private key and the check that an
  EC point lies on its curve. Reason: these are defined in SEC 1, RFC 7748 and
  RFC 8032, not in these RFCs, and these RFCs do not require a receiver to
  check them. They enter as the parameter `KeyMath`, used only by the
  allowed (MAY) rejections `.invalidKey` and `.inconsistentKeyPair`.
* The type-specific contents of attribute values, and of the parameters of
  algorithms outside the scope. Reason: RFC 5958 leaves
  OneAsymmetricKeyAttributes and PrivateKeyAlgorithms as open sets "for local
  profiles" and defines no attribute type; such values are kept as
  transmitted TLV trees, held to the TLV-level rules of the chosen encoding
  (identifier, length, nesting) but not to a type's own content rules.
* The CMS ContentInfo wrapper around AsymmetricKeyPackage and the CMS
  protecting content types (RFC 5958 Section 4). Reason: defined in RFC 5652
  and RFC 5083; a key file does not carry them.
* PEM text (RFC 5958 Section 5, RFC 5915 Section 4). Reason: a textual
  wrapper defined by RFC 7468 and RFC 4648, not a DER format.
* PKCS #12 and .pvk (RFC 5958 Section 5). Reason: other formats, named only
  as alternatives.
-/
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.ModEq

namespace Keys

abbrev Bytes := List UInt8

/-! ## 1. X.690 encodings: identifier, length, TLV trees -/

/-- X.690 8.1.2.2, Table 1: the tag class in bits 8 and 7. -/
inductive TagClass
  | universal
  | application
  | contextSpecific
  | private_
  deriving DecidableEq, Repr

def TagClass.bits : TagClass → Nat
  | .universal => 0
  | .application => 1
  | .contextSpecific => 2
  | .private_ => 3

/-- Base-128 digits of `n`, most significant first, with no leading zero
digit (X.690 8.1.2.4.2 and 8.19.2: "the minimum number of octets"). -/
def base128 (n : Nat) : List Nat :=
  if _h : n < 128 then [n] else base128 (n / 128) ++ [n % 128]
termination_by n
decreasing_by omega

/-- Base-256 digits of `n`, most significant first, no leading zero digit. -/
def base256 (n : Nat) : List Nat :=
  if _h : n < 256 then [n] else base256 (n / 256) ++ [n % 256]
termination_by n
decreasing_by omega

/-- Base-128 digits as octets, bit 8 set on every octet but the last
(X.690 8.1.2.4.2 a and 8.19.2). -/
def continued : List Nat → Bytes
  | [] => []
  | [d] => [d.toUInt8]
  | d :: ds => (d + 128).toUInt8 :: continued ds

/-- X.690 8.1.2: identifier octets. Tag numbers 0 to 30 take the single-octet
form (8.1.2.2, 8.1.2.3); larger numbers take the leading octet with bits 5 to
1 set, then the number in base 128 with no leading `0x80` octet (8.1.2.4).
The constructed bit is bit 6 (8.1.2.5). These rules are the same in BER and
DER. -/
def encodeTag (cls : TagClass) (constructed : Bool) (num : Nat) : Bytes :=
  let lead := cls.bits * 64 + (if constructed then 32 else 0)
  if num ≤ 30 then [(lead + num).toUInt8]
  else (lead + 31).toUInt8 :: continued (base128 num)

/-- Unsigned big-endian value of octets (also RFC 8017 OS2IP). -/
def beValue (b : Bytes) : Nat := b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- X.690 10.1 (DER): the definite form with the minimum number of octets:
the short form for lengths up to 127 (8.1.3.4), otherwise the long form
(8.1.3.5) with no leading zero octet. The long form carries 1 to 126 length
octets: the initial octet `0xFF` is reserved (8.1.3.5 c). `none` when the
length cannot be written. -/
def derLength (n : Nat) : Option Bytes :=
  if n < 128 then some [n.toUInt8]
  else
    let ds := base256 n
    if ds.length ≤ 126 then some ((128 + ds.length).toUInt8 :: ds.map Nat.toUInt8)
    else none

/-- BER lengths, X.690 8.1.3: the short form for 0 to 127 (8.1.3.4) or the
long form with 1 to 126 subsequent octets, leading zero octets allowed, used
for any length at the sender's option (8.1.3.2 b, 8.1.3.5). The indefinite
form is in `BerTlv`. -/
inductive BerLength : Nat → Bytes → Prop
  | short {n : Nat} : n < 128 → BerLength n [n.toUInt8]
  | long {bs : Bytes} : 1 ≤ bs.length → bs.length ≤ 126 →
      BerLength (beValue bs) ((128 + bs.length).toUInt8 :: bs)

/-- A TLV tree: what a BER or DER octet string is made of (X.690 8.1.1).
`prim` is a primitive encoding with its contents octets, `cons` a constructed
encoding with its nested encodings. -/
inductive Tlv
  | prim (cls : TagClass) (num : Nat) (content : Bytes)
  | cons (cls : TagClass) (num : Nat) (children : List Tlv)

def Tlv.cls : Tlv → TagClass
  | .prim c _ _ => c
  | .cons c _ _ => c

def Tlv.num : Tlv → Nat
  | .prim _ n _ => n
  | .cons _ n _ => n

def Tlv.HasTag (t : Tlv) (c : TagClass) (n : Nat) : Prop := t.cls = c ∧ t.num = n

mutual
/-- X.680 8.6: UNIVERSAL 0 is reserved for the encoding rules (it is BER's
end-of-contents marker, X.690 8.1.5); no data value carries it. -/
def Tlv.wf : Tlv → Prop
  | .prim c n _ => ¬ (c = .universal ∧ n = 0)
  | .cons c n ch => ¬ (c = .universal ∧ n = 0) ∧ Tlv.wfList ch

def Tlv.wfList : List Tlv → Prop
  | [] => True
  | t :: ts => t.wf ∧ Tlv.wfList ts
end

mutual
/-- The DER encoding of a tree (X.690 clause 10 on top of clause 8): one
identifier, the minimal definite length, the contents. -/
def Tlv.der : Tlv → Option Bytes
  | .prim c n b => do
      let l ← derLength b.length
      pure (encodeTag c false n ++ l ++ b)
  | .cons c n ch => do
      let body ← Tlv.derList ch
      let l ← derLength body.length
      pure (encodeTag c true n ++ l ++ body)

def Tlv.derList : List Tlv → Option Bytes
  | [] => some []
  | t :: ts => do
      let a ← t.der
      let b ← Tlv.derList ts
      pure (a ++ b)
end

mutual
/-- BER encodings of a tree (X.690 clause 8). Primitive encodings use the
definite form (8.1.3.2 a). Constructed encodings use the definite form or the
indefinite form: `0x80`, the nested encodings, then the end-of-contents octets
`00 00` (8.1.3.6, 8.1.5). -/
inductive BerTlv : Tlv → Bytes → Prop
  | prim {c : TagClass} {n : Nat} {b l : Bytes} :
      BerLength b.length l → BerTlv (.prim c n b) (encodeTag c false n ++ l ++ b)
  | consDefinite {c : TagClass} {n : Nat} {ch : List Tlv} {body l : Bytes} :
      BerSeq ch body → BerLength body.length l →
      BerTlv (.cons c n ch) (encodeTag c true n ++ l ++ body)
  | consIndefinite {c : TagClass} {n : Nat} {ch : List Tlv} {body : Bytes} :
      BerSeq ch body →
      BerTlv (.cons c n ch) (encodeTag c true n ++ [0x80] ++ body ++ [0, 0])

inductive BerSeq : List Tlv → Bytes → Prop
  | nil : BerSeq [] []
  | cons {t : Tlv} {ts : List Tlv} {a b : Bytes} :
      BerTlv t a → BerSeq ts b → BerSeq (t :: ts) (a ++ b)
end

/-- The encoding rules a party uses. -/
inductive Rules
  | der
  | ber
  deriving DecidableEq, Repr

/-- `Encodes r t b`: the octets `b` are exactly one encoding of the tree `t`
under rules `r`, with nothing before or after it. -/
def Encodes : Rules → Tlv → Bytes → Prop
  | .der, t, b => t.wf ∧ t.der = some b
  | .ber, t, b => t.wf ∧ BerTlv t b

/-! ## 2. X.690 contents of the universal types used here -/

/-- X.690 8.3.3: the two's complement value of the contents octets. -/
def twosValue (b : Bytes) : Int :=
  match b with
  | [] => 0
  | x :: _ =>
      if x.toNat ≥ 128 then (beValue b : Int) - (2 : Int) ^ (8 * b.length)
      else (beValue b : Int)

/-- X.690 8.3.1 and 8.3.2 (BER and DER alike): one or more octets; with more
than one, the first nine bits are neither all ones nor all zeros. -/
def IntMinimal (b : Bytes) : Prop :=
  b ≠ [] ∧ ∀ x y rest, b = x :: y :: rest →
    ¬ (x = 0xFF ∧ y.toNat ≥ 128) ∧ ¬ (x = 0 ∧ y.toNat < 128)

/-- An INTEGER (X.690 8.3) under the tag `c`/`n`; INTEGER is always
primitive (8.3.1). -/
def IntTlv (c : TagClass) (n : Nat) (t : Tlv) (i : Int) : Prop :=
  ∃ b, t = .prim c n b ∧ IntMinimal b ∧ twosValue b = i

/-- A universal INTEGER (tag 2). -/
def UInt (t : Tlv) (i : Int) : Prop := IntTlv .universal 2 t i

/-- An OBJECT IDENTIFIER value: its arcs. X.660: at least two arcs, the first
0, 1 or 2, and the second at most 39 under arcs 0 and 1. -/
structure Oid where
  arcs : List Nat
  deriving DecidableEq, Repr

def Oid.valid (o : Oid) : Prop :=
  match o.arcs with
  | x :: y :: _ => x ≤ 2 ∧ (x < 2 → y ≤ 39)
  | _ => False

/-- X.690 8.19.2 to 8.19.4: the first subidentifier is `40 * X + Y`, each
subidentifier in base 128 with the fewest octets. -/
def Oid.content (o : Oid) : Bytes :=
  match o.arcs with
  | x :: y :: rest => continued (base128 (40 * x + y)) ++ rest.flatMap (fun a => continued (base128 a))
  | _ => []

/-- An OBJECT IDENTIFIER (universal 6, primitive: X.690 8.19.1). -/
def OidTlv (t : Tlv) (o : Oid) : Prop := o.valid ∧ t = .prim .universal 6 o.content

/-- A NULL (universal 5, primitive, no contents octets: X.690 8.8). -/
def NullTlv (t : Tlv) : Prop := t = .prim .universal 5 []

mutual
/-- An OCTET STRING value under the tag `c`/`n` (X.690 8.7). Primitive in
both rule sets; in BER also constructed, the value being the concatenation of
the nested OCTET STRING segments (8.7.3). DER: primitive only (10.2). -/
inductive OctetStr : Rules → TagClass → Nat → Tlv → Bytes → Prop
  | prim {r : Rules} {c : TagClass} {n : Nat} {b : Bytes} : OctetStr r c n (.prim c n b) b
  | cons {r : Rules} {c : TagClass} {n : Nat} {segs : List Tlv} {v : Bytes} :
      r = .ber → OctetSegs segs v → OctetStr r c n (.cons c n segs) v

inductive OctetSegs : List Tlv → Bytes → Prop
  | nil : OctetSegs [] []
  | cons {t : Tlv} {ts : List Tlv} {a b : Bytes} :
      OctetStr .ber .universal 4 t a → OctetSegs ts b → OctetSegs (t :: ts) (a ++ b)
end

/-- The eight bits of an octet, most significant first. -/
def byteBits (x : UInt8) : List Bool := (List.range 8).reverse.map (fun i => x.toNat.testBit i)

def bitsOf (b : Bytes) : List Bool := b.flatMap byteBits

/-- Bits to octets, eight at a time, the first bit as the most significant
(RFC 5480 Section 2.2: "the most significant bit of the OCTET STRING value
becomes the most significant bit of the BIT STRING value"). Only applied to
bit strings whose length is a multiple of 8. -/
def bitsToBytes : List Bool → Bytes
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      ([b0, b1, b2, b3, b4, b5, b6, b7].foldl (fun (acc : Nat) (b : Bool) => acc * 2 + (if b = true then 1 else 0)) 0).toUInt8
        :: bitsToBytes rest
  | _ => []

/-- Primitive BIT STRING contents (X.690 8.6.2): the initial octet gives the
number of unused bits in the last octet, 0 to 7 (8.6.2.2); an empty bit string
is the single octet 0 (8.6.2.3). DER: the unused bits are zero (11.2.1). -/
def BitContent (r : Rules) (content : Bytes) (v : List Bool) : Prop :=
  ∃ u rest, content = u :: rest ∧ u.toNat ≤ 7 ∧ (rest = [] → u.toNat = 0) ∧
    v = (bitsOf rest).take (8 * rest.length - u.toNat) ∧
    (r = .der → ∀ x ∈ (bitsOf rest).drop (8 * rest.length - u.toNat), x = false)

mutual
/-- A BIT STRING value under the tag `c`/`n` (X.690 8.6). In BER also
constructed from BIT STRING segments, each but the last a whole number of
octets (8.6.4). DER: primitive only (10.2). -/
inductive BitStr : Rules → TagClass → Nat → Tlv → List Bool → Prop
  | prim {r : Rules} {c : TagClass} {n : Nat} {b : Bytes} {v : List Bool} :
      BitContent r b v → BitStr r c n (.prim c n b) v
  | cons {r : Rules} {c : TagClass} {n : Nat} {segs : List Tlv} {v : List Bool} :
      r = .ber → BitSegs segs v → BitStr r c n (.cons c n segs) v

inductive BitSegs : List Tlv → List Bool → Prop
  | nil : BitSegs [] []
  | last {t : Tlv} {v : List Bool} : BitStr .ber .universal 3 t v → BitSegs [t] v
  | cons {t t' : Tlv} {ts : List Tlv} {v w : List Bool} :
      BitStr .ber .universal 3 t v → v.length % 8 = 0 → BitSegs (t' :: ts) w →
      BitSegs (t :: t' :: ts) (v ++ w)
end

/-- `b` padded with zero octets at its end to length `n`. -/
def padTo (b : Bytes) (n : Nat) : Bytes := b ++ List.replicate (n - b.length) 0

/-- X.690 11.6: set-of components compared "as octet strings with the shorter
components being padded at their trailing end with 0-octets". -/
def X690Le (a b : Bytes) : Prop :=
  let n := max a.length b.length
  padTo a n = padTo b n ∨ padTo a n < padTo b n

/-- X.690 11.6 (DER only): the encodings of the components of a SET OF value
appear in ascending order. BER: any order (8.12.3). -/
def SetOfOrder (r : Rules) (elems : List Tlv) : Prop :=
  r = .der → elems.Pairwise (fun a b => ∀ x y, a.der = some x → b.der = some y → X690Le x y)

/-! ## 3. ASN.1 structures, as parsed from TLV trees

Each `...Tlv` relation says exactly which trees are a value of the type and
which value they carry. Tags follow the modules: RFC 5958 Appendix A is
`DEFINITIONS IMPLICIT TAGS`, so `[0] Attributes` is a constructed `[0]` whose
contents are the SET OF components, and `[1] PublicKey` is a BIT STRING
encoding with tag `[1]` (the RFC 8410 Section 10.3 example shows `81 21 00
...`). RFC 5915 gives no module; its structure comes from SEC 1, whose module
uses explicit tags, and `[0] ECParameters` is a CHOICE and so always
explicit (X.680 31.2.7); `[0]` and `[1]` in ECPrivateKey therefore wrap a
complete inner encoding. -/

/-- RFC 5911 (`Attribute{}` imported by RFC 5958 Appendix A):
`SEQUENCE { attrType OBJECT IDENTIFIER, attrValues SET OF ... }`. The values
are open types, kept as their TLV trees. -/
structure Attribute where
  attrType : Oid
  values : List Tlv

def AttributeTlv (r : Rules) (t : Tlv) (a : Attribute) : Prop :=
  ∃ ot, t = .cons .universal 16 [ot, .cons .universal 17 a.values] ∧
    OidTlv ot a.attrType ∧ SetOfOrder r a.values

/-- RFC 5958 Section 2: `attributes [0] Attributes OPTIONAL` with
`Attributes ::= SET OF Attribute`, implicitly tagged. -/
def AttributesTlv (r : Rules) (t : Tlv) (as : List Attribute) : Prop :=
  ∃ ts, t = .cons .contextSpecific 0 ts ∧ List.Forall₂ (AttributeTlv r) ts as ∧ SetOfOrder r ts

/-- AlgorithmIdentifier (RFC 8410 Section 3, RFC 5958 Appendix A via
RFC 5912): `SEQUENCE { algorithm OBJECT IDENTIFIER, parameters ANY DEFINED
BY algorithm OPTIONAL }`. -/
structure AlgId where
  algorithm : Oid
  parameters : Option Tlv

def AlgIdTlv (t : Tlv) (a : AlgId) : Prop :=
  ∃ ot rest, t = .cons .universal 16 (ot :: rest) ∧ OidTlv ot a.algorithm ∧
    ((rest = [] ∧ a.parameters = none) ∨ (∃ p, rest = [p] ∧ a.parameters = some p))

/-- OneAsymmetricKey (RFC 5958 Section 2; PrivateKeyInfo of RFC 5208
Section 5 is the same structure at version v1), field by field, before the
algorithm-specific reading of `privateKey`. `extensions` holds unknown
components after `publicKey`: the type ends in an extension marker
(`..., [[2: publicKey [1] PublicKey OPTIONAL]], ...`), so later versions may
add components there (X.680 clause 52). -/
structure RawOak where
  version : Int
  privateKeyAlgorithm : AlgId
  privateKey : Bytes
  attributes : Option (List Attribute)
  publicKey : Option (List Bool)
  extensions : List Tlv

def OakTlv (r : Rules) (t : Tlv) (k : RawOak) : Prop :=
  ∃ vt at_ pt rest, t = .cons .universal 16 (vt :: at_ :: pt :: rest) ∧
    UInt vt k.version ∧ AlgIdTlv at_ k.privateKeyAlgorithm ∧
    OctetStr r .universal 4 pt k.privateKey ∧
    ∃ attrPart pubPart, rest = attrPart ++ pubPart ++ k.extensions ∧
      (match k.attributes with
        | none => attrPart = []
        | some as => ∃ x, attrPart = [x] ∧ AttributesTlv r x as) ∧
      (match k.publicKey with
        | none => pubPart = []
        | some bits => ∃ x, pubPart = [x] ∧ BitStr r .contextSpecific 1 x bits) ∧
      (∀ x ∈ k.extensions, ¬ x.HasTag .contextSpecific 0 ∧ ¬ x.HasTag .contextSpecific 1)

/-- RFC 5958 Section 2: `AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF
OneAsymmetricKey`. The size bound is the rule `.emptyPackage`. -/
def PackageTlv (r : Rules) (t : Tlv) (ks : List RawOak) : Prop :=
  ∃ ts, t = .cons .universal 16 ts ∧ List.Forall₂ (OakTlv r) ts ks

/-- EncryptedPrivateKeyInfo (RFC 5208 Section 6, RFC 5958 Section 3):
`SEQUENCE { encryptionAlgorithm AlgorithmIdentifier, encryptedData OCTET
STRING }`. -/
structure EncryptedPrivateKeyInfo where
  encryptionAlgorithm : AlgId
  encryptedData : Bytes

def EpkiTlv (r : Rules) (t : Tlv) (v : EncryptedPrivateKeyInfo) : Prop :=
  ∃ at_ dt, t = .cons .universal 16 [at_, dt] ∧ AlgIdTlv at_ v.encryptionAlgorithm ∧
    OctetStr r .universal 4 dt v.encryptedData

/-- RFC 8017 A.1.2: `OtherPrimeInfo ::= SEQUENCE { prime, exponent,
coefficient }`, all INTEGER. -/
structure OtherPrimeInfo where
  prime : Int
  exponent : Int
  coefficient : Int

def OtherPrimeTlv (t : Tlv) (o : OtherPrimeInfo) : Prop :=
  ∃ a b c, t = .cons .universal 16 [a, b, c] ∧ UInt a o.prime ∧ UInt b o.exponent ∧
    UInt c o.coefficient

/-- RFC 8017 A.1.2: RSAPrivateKey. `otherPrimeInfos` is `SEQUENCE SIZE
(1..MAX) OF OtherPrimeInfo`; an empty one parses here and breaks the rule
`.rsaOtherPrimes`. -/
structure RsaPrivateKey where
  version : Int
  modulus : Int
  publicExponent : Int
  privateExponent : Int
  prime1 : Int
  prime2 : Int
  exponent1 : Int
  exponent2 : Int
  coefficient : Int
  otherPrimeInfos : Option (List OtherPrimeInfo)

def RsaPrivateKeyTlv (t : Tlv) (k : RsaPrivateKey) : Prop :=
  ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 rest,
    t = .cons .universal 16 ([a0, a1, a2, a3, a4, a5, a6, a7, a8] ++ rest) ∧
    UInt a0 k.version ∧ UInt a1 k.modulus ∧ UInt a2 k.publicExponent ∧
    UInt a3 k.privateExponent ∧ UInt a4 k.prime1 ∧ UInt a5 k.prime2 ∧
    UInt a6 k.exponent1 ∧ UInt a7 k.exponent2 ∧ UInt a8 k.coefficient ∧
    (match k.otherPrimeInfos with
      | none => rest = []
      | some os => ∃ ys, rest = [.cons .universal 16 ys] ∧ List.Forall₂ OtherPrimeTlv ys os)

/-- RFC 8017 A.1.1: `RSAPublicKey ::= SEQUENCE { modulus INTEGER,
publicExponent INTEGER }`. -/
structure RsaPublicKey where
  modulus : Int
  publicExponent : Int
  deriving DecidableEq

def RsaPublicKeyTlv (t : Tlv) (k : RsaPublicKey) : Prop :=
  ∃ a b, t = .cons .universal 16 [a, b] ∧ UInt a k.modulus ∧ UInt b k.publicExponent

/-- RFC 5915 Section 3: ECPrivateKey. `parameters` holds the ECParameters
value inside `[0]`, `publicKey` the BIT STRING value inside `[1]`. -/
structure EcPrivateKey where
  version : Int
  privateKey : Bytes
  parameters : Option Tlv
  publicKey : Option (List Bool)

def EcPrivateKeyTlv (r : Rules) (t : Tlv) (k : EcPrivateKey) : Prop :=
  ∃ vt pt rest, t = .cons .universal 16 (vt :: pt :: rest) ∧ UInt vt k.version ∧
    OctetStr r .universal 4 pt k.privateKey ∧
    ∃ a b, rest = a ++ b ∧
      (match k.parameters with
        | none => a = []
        | some p => a = [.cons .contextSpecific 0 [p]]) ∧
      (match k.publicKey with
        | none => b = []
        | some bits => ∃ x, b = [.cons .contextSpecific 1 [x]] ∧ BitStr r .universal 3 x bits)

/-! ## 4. Algorithms and curves -/

/-- RFC 8017 A.1: `rsaEncryption ::= { pkcs-1 1 }`, 1.2.840.113549.1.1.1. -/
def oidRsaEncryption : Oid := ⟨[1, 2, 840, 113549, 1, 1, 1]⟩
/-- RFC 5480 Section 2.1.1: id-ecPublicKey, 1.2.840.10045.2.1. -/
def oidEcPublicKey : Oid := ⟨[1, 2, 840, 10045, 2, 1]⟩
/-- RFC 5480 Section 2.1.2: id-ecDH, 1.3.132.1.12. -/
def oidEcDH : Oid := ⟨[1, 3, 132, 1, 12]⟩
/-- RFC 5480 Section 2.1.2: id-ecMQV, 1.3.132.1.13. -/
def oidEcMQV : Oid := ⟨[1, 3, 132, 1, 13]⟩
/-- RFC 8410 Section 3: id-X25519, 1.3.101.110. -/
def oidX25519 : Oid := ⟨[1, 3, 101, 110]⟩
/-- RFC 8410 Section 3: id-X448, 1.3.101.111. -/
def oidX448 : Oid := ⟨[1, 3, 101, 111]⟩
/-- RFC 8410 Section 3: id-Ed25519, 1.3.101.112. -/
def oidEd25519 : Oid := ⟨[1, 3, 101, 112]⟩
/-- RFC 8410 Section 3: id-Ed448, 1.3.101.113. -/
def oidEd448 : Oid := ⟨[1, 3, 101, 113]⟩

/-- The EC algorithms that carry an ECPrivateKey (RFC 5915 Section 1 a). -/
inductive EcAlg
  | ecPublicKey
  | ecDH
  | ecMQV
  deriving DecidableEq, Repr

/-- The named curves in scope (RFC 5480 Section 2.1.1.1). -/
inductive Curve
  | p256
  | p384
  | p521
  deriving DecidableEq, Repr

/-- RFC 5480 Section 2.1.1.1: secp256r1 1.2.840.10045.3.1.7, secp384r1
1.3.132.0.34, secp521r1 1.3.132.0.35. -/
def Curve.oid : Curve → Oid
  | .p256 => ⟨[1, 2, 840, 10045, 3, 1, 7]⟩
  | .p384 => ⟨[1, 3, 132, 0, 34]⟩
  | .p521 => ⟨[1, 3, 132, 0, 35]⟩

/-- The order n of the base point (FIPS 186-4 D.1.2, SEC 2 2.4). -/
def Curve.order : Curve → Nat
  | .p256 => 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
  | .p384 => 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
  | .p521 => 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

/-- RFC 5915 Section 3: the privateKey octet string has length
`ceiling(log2(n)/8)`. For n not a power of two (each order is an odd prime)
this is `ceiling(bitlength(n)/8)`, and `bitlength(n) = log2(n) + 1` with the
floor `Nat.log2`. -/
def Curve.privateKeyLength (c : Curve) : Nat := (Nat.log2 c.order + 8) / 8

/-- Octets of a field element (SEC 1 2.3.5, used by 2.3.3): 32, 48, 66. -/
def Curve.fieldBytes : Curve → Nat
  | .p256 => 32
  | .p384 => 48
  | .p521 => 66

def allCurves : List Curve := [.p256, .p384, .p521]

/-- The named curve carried by ECParameters, if it is one in scope. -/
def curveOfParams : Option Tlv → Option Curve
  | some (.prim .universal 6 b) => allCurves.find? (fun c => c.oid.content == b)
  | _ => none

/-- The four algorithms of RFC 8410. -/
inductive CurveAlg
  | x25519
  | x448
  | ed25519
  | ed448
  deriving DecidableEq, Repr

/-- Private key length in octets: RFC 7748 Sections 5 and 6 (X25519 32,
X448 56), RFC 8032 Sections 5.1.5 and 5.2.5 (Ed25519 32, Ed448 57); RFC 8410
Section 7 points to these documents for the encoded key. -/
def CurveAlg.keyLength : CurveAlg → Nat
  | .x25519 => 32
  | .x448 => 56
  | .ed25519 => 32
  | .ed448 => 57

/-- Public key length in octets: RFC 7748 Sections 5 and 6 (32, 56),
RFC 8032 Sections 5.1.5 and 5.2.5 (32, 57). -/
def CurveAlg.publicKeyLength : CurveAlg → Nat
  | .x25519 => 32
  | .x448 => 56
  | .ed25519 => 32
  | .ed448 => 57

inductive AlgClass
  | rsa
  | ec (a : EcAlg)
  | curve (a : CurveAlg)
  | unknown
  deriving DecidableEq

def classify (o : Oid) : AlgClass :=
  if o = oidRsaEncryption then .rsa
  else if o = oidEcPublicKey then .ec .ecPublicKey
  else if o = oidEcDH then .ec .ecDH
  else if o = oidEcMQV then .ec .ecMQV
  else if o = oidX25519 then .curve .x25519
  else if o = oidX448 then .curve .x448
  else if o = oidEd25519 then .curve .ed25519
  else if o = oidEd448 then .curve .ed448
  else .unknown

/-! ## 5. Error codes -/

/-- One code per rule. Which codes a decoder may report for an input is given
per format by `Format.must` and `Format.may`. -/
inductive Error
  /-- The octets are not one BER (or DER) encoding of a TLV tree: bad
  identifier, bad or non-minimal length, truncation, trailing octets, a
  reserved tag (X.690 8.1, 10.1). -/
  | tlv
  /-- A TLV tree, but not a value of the ASN.1 type: wrong tag, missing,
  extra or misordered component, a constructed string under DER, bad INTEGER,
  OBJECT IDENTIFIER, NULL or BIT STRING contents, SET OF out of order under
  DER (X.690 8.3, 8.6, 8.7, 8.8, 8.19, 10.2, 11.2, 11.6). -/
  | asn1
  /-- A version number the structure does not define (RFC 5958 Appendix A,
  RFC 5915 Section 3, RFC 8017 A.1.2). -/
  | unsupportedVersion
  /-- OneAsymmetricKey version v1 with publicKey present (RFC 5958
  Section 2). -/
  | versionMismatch
  /-- RSAPrivateKey: version 0 with otherPrimeInfos, version 1 without, or an
  empty otherPrimeInfos (RFC 8017 A.1.2). -/
  | rsaOtherPrimes
  /-- Algorithm parameters break the algorithm's rule (RFC 8017 A.1 and A.2.1,
  RFC 5480 Section 2.1.1, RFC 8410 Section 3, RFC 5915 Section 3). -/
  | algorithmParameters
  /-- A private-key algorithm outside the scope (MAY reject). -/
  | unsupportedAlgorithm
  /-- A named curve outside the scope. -/
  | unsupportedCurve
  /-- ECPrivateKey without parameters (RFC 5915 Section 3). -/
  | missingParameters
  /-- ECPrivateKey parameters name another curve than the
  privateKeyAlgorithm parameters. -/
  | curveMismatch
  /-- The private key has the wrong length for its algorithm (RFC 5915
  Section 3, RFC 8410 Section 7). -/
  | privateKeyLength
  /-- A public key that is not in its algorithm's format (RFC 5480
  Section 2.2, RFC 8410 Section 7, RFC 8017 A.1). -/
  | publicKeyFormat
  /-- A compressed EC point, whose support is optional (RFC 5480
  Section 2.2: MAY support). -/
  | unsupportedPointFormat
  /-- Components after publicKey that this version does not define. -/
  | unknownExtension
  /-- Key values that are not a valid key (RFC 8017 Section 3, SEC 1). -/
  | invalidKey
  /-- A public key that does not belong to the private key. -/
  | inconsistentKeyPair
  /-- An AsymmetricKeyPackage with no key (RFC 5958 Section 2, SIZE (1..MAX)). -/
  | emptyPackage
  deriving DecidableEq, Repr

/-- The rules of an encoding layer: input that is no TLV encoding gives
`.tlv`, a tree that is not the type gives `.asn1`, and a parsed value gives
the codes its own rules give. -/
def LayerMust {α : Type} (r : Rules) (shape : Tlv → α → Prop) (rules : α → Error → Prop)
    (bytes : Bytes) (e : Error) : Prop :=
  (e = .tlv ∧ ¬ ∃ t, Encodes r t bytes) ∨
  (e = .asn1 ∧ (∃ t, Encodes r t bytes) ∧ ¬ ∃ t a, Encodes r t bytes ∧ shape t a) ∨
  (∃ t a, Encodes r t bytes ∧ shape t a ∧ rules a e)

/-- The same for the checks a decoder may make: they apply to a parsed
value. -/
def LayerMay {α : Type} (r : Rules) (shape : Tlv → α → Prop) (rules : α → Error → Prop)
    (bytes : Bytes) (e : Error) : Prop :=
  ∃ t a, Encodes r t bytes ∧ shape t a ∧ rules a e

/-! ## 6. Key mathematics -/

/-- What these RFCs delegate to SEC 1, RFC 7748 and RFC 8032: whether a
public key belongs to a private key, and whether an EC point lies on its
curve. Used only by allowed (MAY) rejections. -/
inductive KeyKind
  | ec (c : Curve)
  | curve (a : CurveAlg)

structure KeyMath where
  /-- `pairMatches k priv pub`: `pub` is the public key of `priv`. -/
  pairMatches : KeyKind → Bytes → Bytes → Prop
  /-- `ecPointValid c pub`: the encoded point is a point of curve `c`
  (SEC 1 3.2.2). -/
  ecPointValid : Curve → Bytes → Prop

/-- λ(n) = LCM(r_1 - 1, ..., r_u - 1) (RFC 8017 Section 3.1). -/
def carmichael (ps : List Nat) : Nat := ps.foldr (fun p acc => Nat.lcm (p - 1) acc) 1

/-- RFC 8017 Section 3.1: "the RSA modulus n is a product of u distinct odd
primes r_i, i = 1, 2, ..., u, where u >= 2, and the RSA public exponent e is
an integer between 3 and n - 1 satisfying GCD(e, λ(n)) = 1". -/
def RsaPublicMath (n e : Int) (ps : List Nat) : Prop :=
  2 ≤ ps.length ∧ ps.Nodup ∧ (∀ p ∈ ps, p.Prime ∧ p % 2 = 1) ∧ n = (ps.prod : Nat) ∧
  3 ≤ e ∧ e ≤ n - 1 ∧ Int.gcd e (carmichael ps) = 1

def RsaPublicKey.MathValid (k : RsaPublicKey) : Prop :=
  ∃ ps, RsaPublicMath k.modulus k.publicExponent ps

/-- The primes r_1, ..., r_u of an RSAPrivateKey, in order (RFC 8017 A.1.2:
prime1, prime2, then otherPrimeInfos "in order"). -/
def RsaPrivateKey.primes (k : RsaPrivateKey) : List Int :=
  [k.prime1, k.prime2] ++ (k.otherPrimeInfos.getD []).map (·.prime)

/-- RFC 8017 Section 3.2 (both representations) and A.1.2 (the meaning of
each field). -/
def RsaPrivateKey.MathValid (k : RsaPrivateKey) : Prop :=
  let rs := k.primes
  let ps := rs.map Int.toNat
  let lam : Int := (carmichael ps : Nat)
  let d := k.privateExponent
  let e := k.publicExponent
  (∀ x ∈ rs, 0 < x) ∧
  RsaPublicMath k.modulus e ps ∧
  -- Section 3.2, first representation: 0 < d < n and e * d == 1 (mod λ(n)).
  0 < d ∧ d < k.modulus ∧ e * d ≡ 1 [ZMOD lam] ∧
  -- A.1.2: exponent1 is d mod (p - 1); Section 3.2: 0 < dP < p, e * dP == 1 (mod (p - 1)).
  k.exponent1 = d % (k.prime1 - 1) ∧ 0 < k.exponent1 ∧ k.exponent1 < k.prime1 ∧
    e * k.exponent1 ≡ 1 [ZMOD (k.prime1 - 1)] ∧
  -- A.1.2: exponent2 is d mod (q - 1); Section 3.2: 0 < dQ < q, e * dQ == 1 (mod (q - 1)).
  k.exponent2 = d % (k.prime2 - 1) ∧ 0 < k.exponent2 ∧ k.exponent2 < k.prime2 ∧
    e * k.exponent2 ≡ 1 [ZMOD (k.prime2 - 1)] ∧
  -- A.1.2: coefficient is q^(-1) mod p; Section 3.2: 0 < qInv < p, q * qInv == 1 (mod p).
  0 < k.coefficient ∧ k.coefficient < k.prime1 ∧ k.prime2 * k.coefficient ≡ 1 [ZMOD k.prime1] ∧
  -- A.1.2 and Section 3.2 for i = 3, ..., u: d_i = d mod (r_i - 1),
  -- e * d_i == 1 (mod (r_i - 1)), 0 < t_i < r_i, R_i * t_i == 1 (mod r_i)
  -- with R_i = r_1 * ... * r_(i-1).
  (∀ j (h : j < (k.otherPrimeInfos.getD []).length),
    let o := (k.otherPrimeInfos.getD [])[j]
    let R := (rs.take (j + 2)).prod
    o.exponent = d % (o.prime - 1) ∧ e * o.exponent ≡ 1 [ZMOD (o.prime - 1)] ∧
    0 < o.coefficient ∧ o.coefficient < o.prime ∧ R * o.coefficient ≡ 1 [ZMOD o.prime])

/-! ## 7. The rules -/

/-! ### AlgorithmIdentifier of a private key -/

/-- MUST rules on privateKeyAlgorithm. -/
def AlgMust (a : AlgId) : Error → Prop
  | .algorithmParameters =>
      match classify a.algorithm with
      -- RFC 8017 A.1: the parameters "SHALL have a value of type NULL";
      -- A.2.1: "the parameters MUST be present and MUST be NULL".
      | .rsa => ¬ ∃ p, a.parameters = some p ∧ NullTlv p
      -- RFC 5480 2.1.1 and 2.1.2: ECParameters "MUST always be present";
      -- only namedCurve; implicitCurve and specifiedCurve "MUST NOT be used".
      | .ec _ => a.parameters = none ∨ ∃ p, a.parameters = some p ∧ ¬ ∃ o, OidTlv p o
      -- RFC 8410 Section 3: "For all of the OIDs, the parameters MUST be absent."
      | .curve _ => a.parameters ≠ none
      | .unknown => False
  | .unsupportedCurve =>
      (∃ x, classify a.algorithm = .ec x) ∧
      ∃ p o, a.parameters = some p ∧ OidTlv p o ∧ ∀ c : Curve, o ≠ c.oid
  | _ => False

/-- RFC 5958 Appendix A: PrivateKeyAlgorithms is an open set ("for local
profiles"); a decoder may reject an algorithm it does not support. -/
def AlgMay (a : AlgId) : Error → Prop
  | .unsupportedAlgorithm => classify a.algorithm = .unknown
  | _ => False

/-! ### EC public keys (ECPoint, RFC 5480 Section 2.2) -/

/-- Whole octets with first octet 0x04 (uncompressed), 0x02 or 0x03
(compressed); "The public key MUST be rejected if any other value is included
in the first octet"; the hybrid form "MUST NOT be used". -/
def EcPointPrefixOk (bits : List Bool) : Prop :=
  bits.length % 8 = 0 ∧ ∃ x rest, bitsToBytes bits = x :: rest ∧ (x = 2 ∨ x = 3 ∨ x = 4)

/-- SEC 1 2.3.3: an uncompressed point is 0x04 and two field elements, a
compressed point 0x02 or 0x03 and one. -/
def EcPointLengthOk (c : Curve) (bits : List Bool) : Prop :=
  ∃ x rest, bitsToBytes bits = x :: rest ∧
    ((x = 4 ∧ rest.length = 2 * c.fieldBytes) ∨ ((x = 2 ∨ x = 3) ∧ rest.length = c.fieldBytes))

def EcPointCompressed (bits : List Bool) : Prop :=
  ∃ x rest, bitsToBytes bits = x :: rest ∧ (x = 2 ∨ x = 3)

def EcPublicMust (curve : Option Curve) (bits : List Bool) : Error → Prop
  | .publicKeyFormat => ¬ EcPointPrefixOk bits ∨ ∃ c, curve = some c ∧ ¬ EcPointLengthOk c bits
  | _ => False

def EcPublicMay (km : KeyMath) (curve : Option Curve) (priv : Bytes) (bits : List Bool) :
    Error → Prop
  -- RFC 5480 2.2: implementations "MAY support the compressed form".
  | .unsupportedPointFormat => EcPointCompressed bits
  | .invalidKey =>
      ∃ c, curve = some c ∧ EcPointPrefixOk bits ∧ EcPointLengthOk c bits ∧
        ¬ km.ecPointValid c (bitsToBytes bits)
  | .inconsistentKeyPair =>
      ∃ c, curve = some c ∧ EcPointPrefixOk bits ∧ EcPointLengthOk c bits ∧
        ¬ km.pairMatches (.ec c) priv (bitsToBytes bits)
  | _ => False

/-! ### ECPrivateKey (RFC 5915 Section 3) -/

/-- Where an ECPrivateKey is read: on its own, or inside PrivateKeyInfo whose
privateKeyAlgorithm names the curve (if one in scope). -/
inductive EcCtx
  | standalone
  | inPkcs8 (outer : Option Curve)
  deriving DecidableEq

/-- The curve of the key: its own parameters, else the privateKeyAlgorithm's. -/
def ecKeyCurve (ctx : EcCtx) (k : EcPrivateKey) : Option Curve :=
  match k.parameters with
  | some p => curveOfParams (some p)
  | none =>
      match ctx with
      | .inPkcs8 o => o
      | .standalone => none

def EcKeyMust (ctx : EcCtx) (k : EcPrivateKey) : Error → Prop
  -- "version ... SHALL be set to ecPrivkeyVer1 ... one (1)"; the type is
  -- INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1), with no extension marker.
  | .unsupportedVersion => k.version ≠ 1
  -- "only the namedCurve CHOICE is permitted".
  | .algorithmParameters => ∃ p, k.parameters = some p ∧ ¬ ∃ o, OidTlv p o
  | .unsupportedCurve => ∃ p o, k.parameters = some p ∧ OidTlv p o ∧ ∀ c : Curve, o ≠ c.oid
  -- "implementations that conform to this document MUST always include the
  -- parameters field". Without them and without a curve from the
  -- privateKeyAlgorithm the key has no curve.
  | .missingParameters => k.parameters = none ∧ (ctx = .standalone ∨ ctx = .inPkcs8 none)
  -- The parameters are "the elliptic curve domain parameters associated to the
  -- private key"; two different curves for one key cannot both be.
  | .curveMismatch =>
      ∃ c c', ctx = .inPkcs8 (some c') ∧ curveOfParams k.parameters = some c ∧ c ≠ c'
  -- privateKey "is an octet string of length ceiling (log2(n)/8)".
  | .privateKeyLength => ∃ c, ecKeyCurve ctx k = some c ∧ k.privateKey.length ≠ c.privateKeyLength
  | e => ∃ bits, k.publicKey = some bits ∧ EcPublicMust (ecKeyCurve ctx k) bits e

def EcKeyMay (km : KeyMath) (ctx : EcCtx) (k : EcPrivateKey) : Error → Prop
  -- Inside PrivateKeyInfo the curve is known from privateKeyAlgorithm; the
  -- ASN.1 marks parameters OPTIONAL and the MUST binds the generator, so a
  -- receiver may accept or reject.
  | .missingParameters => k.parameters = none ∧ ∃ c, ctx = .inPkcs8 (some c)
  -- The private key is an integer in [1, n - 1] (SEC 1 3.2.1), here as the
  -- I2OSP octets (RFC 5915 Section 3).
  | .invalidKey =>
      (∃ c, ecKeyCurve ctx k = some c ∧ k.privateKey.length = c.privateKeyLength ∧
        ¬ (1 ≤ beValue k.privateKey ∧ beValue k.privateKey < c.order)) ∨
      (∃ bits, k.publicKey = some bits ∧
        EcPublicMay km (ecKeyCurve ctx k) k.privateKey bits .invalidKey)
  | e => ∃ bits, k.publicKey = some bits ∧ EcPublicMay km (ecKeyCurve ctx k) k.privateKey bits e

/-! ### RSAPrivateKey (RFC 8017 A.1.2) -/

def RsaKeyMust (k : RsaPrivateKey) : Error → Prop
  -- Version ::= INTEGER { two-prime(0), multi(1) }: "It SHALL be 0 ... unless
  -- multi-prime is used; in which case, it SHALL be 1."
  | .unsupportedVersion => k.version ≠ 0 ∧ k.version ≠ 1
  -- otherPrimeInfos "SHALL be omitted if version is 0 and SHALL contain at
  -- least one instance of OtherPrimeInfo if version is 1";
  -- SEQUENCE SIZE(1..MAX).
  | .rsaOtherPrimes =>
      (k.version = 0 ∧ k.otherPrimeInfos ≠ none) ∨
      (k.version = 1 ∧ k.otherPrimeInfos = none) ∨
      k.otherPrimeInfos = some []
  | _ => False

/-- A decoder may check the key against RFC 8017 Section 3.2; the RFC does
not require a receiver to. -/
def RsaKeyMay (k : RsaPrivateKey) : Error → Prop
  | .invalidKey => ¬ k.MathValid
  | _ => False

/-- RFC 8017 A.1: rsaEncryption "identifies RSA public and private keys as
defined in Appendices A.1.1 and A.1.2", so the publicKey of an rsaEncryption
OneAsymmetricKey is an RSAPublicKey in a whole number of octets. -/
def RsaPubOfBits (r : Rules) (bits : List Bool) (pk : RsaPublicKey) : Prop :=
  bits.length % 8 = 0 ∧ ∃ t, Encodes r t (bitsToBytes bits) ∧ RsaPublicKeyTlv t pk

/-! ### CurvePrivateKey (RFC 8410 Section 7) -/

def CurveKeyMust (a : CurveAlg) (key : Bytes) : Error → Prop
  | .privateKeyLength => key.length ≠ a.keyLength
  | _ => False

/-- RFC 8410 Section 7: publicKey "will hold the encoded key as defined in
[RFC7748] and [RFC8032]": whole octets of the algorithm's length. -/
def CurvePublicMust (a : CurveAlg) (bits : List Bool) : Error → Prop
  | .publicKeyFormat => bits.length ≠ 8 * a.publicKeyLength
  | _ => False

/-- RFC 8410 Section 7 note: a receiver may "do a consistency check on the key
pair". -/
def CurvePublicMay (km : KeyMath) (a : CurveAlg) (priv : Bytes) (bits : List Bool) :
    Error → Prop
  | .inconsistentKeyPair =>
      bits.length = 8 * a.publicKeyLength ∧ ¬ km.pairMatches (.curve a) priv (bitsToBytes bits)
  | _ => False

/-! ### OneAsymmetricKey (RFC 5958 Section 2) -/

def oakOuterCurve (k : RawOak) : Option Curve := curveOfParams k.privateKeyAlgorithm.parameters

def OakMust (r : Rules) (k : RawOak) (e : Error) : Prop :=
  -- Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2): only v1 and v2 are
  -- defined.
  (e = .unsupportedVersion ∧ k.version ≠ 0 ∧ k.version ≠ 1) ∨
  -- "If publicKey is present, then version is set to v2"; Appendix A: "If any
  -- items tagged as version 2 are used, the version must be v2".
  (e = .versionMismatch ∧ k.version = 0 ∧ k.publicKey ≠ none) ∨
  AlgMust k.privateKeyAlgorithm e ∨
  match classify k.privateKeyAlgorithm.algorithm with
  | .rsa =>
      -- privateKey holds an RSAPrivateKey (RFC 5208 Section 5, RFC 5958 Section 2).
      LayerMust r RsaPrivateKeyTlv RsaKeyMust k.privateKey e ∨
      (e = .publicKeyFormat ∧ ∃ bits, k.publicKey = some bits ∧ ¬ ∃ pk, RsaPubOfBits r bits pk)
  | .ec _ =>
      -- privateKey holds an ECPrivateKey (RFC 5915 Section 1 b).
      LayerMust r (EcPrivateKeyTlv r) (EcKeyMust (.inPkcs8 (oakOuterCurve k))) k.privateKey e ∨
      (∃ bits, k.publicKey = some bits ∧ EcPublicMust (oakOuterCurve k) bits e)
  | .curve a =>
      -- privateKey holds the octets of a CurvePrivateKey (RFC 8410 Section 7).
      LayerMust r (OctetStr r .universal 4) (CurveKeyMust a) k.privateKey e ∨
      (∃ bits, k.publicKey = some bits ∧ CurvePublicMust a bits e)
  | .unknown => False

def OakMay (km : KeyMath) (r : Rules) (k : RawOak) (e : Error) : Prop :=
  AlgMay k.privateKeyAlgorithm e ∨
  -- Components beyond publicKey belong to a later version; X.680 extension
  -- handling lets a receiver skip them, and nothing here requires it to.
  (e = .unknownExtension ∧ k.extensions ≠ []) ∨
  match classify k.privateKeyAlgorithm.algorithm with
  | .rsa =>
      LayerMay r RsaPrivateKeyTlv RsaKeyMay k.privateKey e ∨
      -- RFC 5958 Section 2: RSA public keys are included in RSAPrivateKey; a
      -- separate publicKey that differs from (n, e) does not belong to the key.
      (e = .inconsistentKeyPair ∧ ∃ bits pk t rk, k.publicKey = some bits ∧ RsaPubOfBits r bits pk ∧
        Encodes r t k.privateKey ∧ RsaPrivateKeyTlv t rk ∧
        (pk.modulus ≠ rk.modulus ∨ pk.publicExponent ≠ rk.publicExponent))
  | .ec _ =>
      LayerMay r (EcPrivateKeyTlv r) (EcKeyMay km (.inPkcs8 (oakOuterCurve k))) k.privateKey e ∨
      (∃ bits t ek, k.publicKey = some bits ∧ Encodes r t k.privateKey ∧ EcPrivateKeyTlv r t ek ∧
        EcPublicMay km (oakOuterCurve k) ek.privateKey bits e)
  | .curve a =>
      ∃ bits t key, k.publicKey = some bits ∧ Encodes r t k.privateKey ∧
        OctetStr r .universal 4 t key ∧ CurvePublicMay km a key bits e
  | .unknown => False

/-! ## 8. Meanings -/

/-- The key a OneAsymmetricKey carries, read by its algorithm. -/
inductive KeyMaterial
  /-- rsaEncryption: the RSAPrivateKey, and the publicKey field read as an
  RSAPublicKey when present. -/
  | rsa (key : RsaPrivateKey) (publicKey : Option RsaPublicKey)
  /-- An EC algorithm on curve `curve` (from privateKeyAlgorithm), with the
  ECPrivateKey. -/
  | ec (alg : EcAlg) (curve : Curve) (key : EcPrivateKey)
  /-- An RFC 8410 algorithm: the CurvePrivateKey octets (the private key), and
  the publicKey octets when present. -/
  | curve (alg : CurveAlg) (privateKey : Bytes) (publicKey : Option Bytes)
  /-- An algorithm outside the scope, accepted as opaque octets. -/
  | other

def MaterialOf (r : Rules) (k : RawOak) : KeyMaterial → Prop
  | .rsa key pub =>
      classify k.privateKeyAlgorithm.algorithm = .rsa ∧
      (∃ t, Encodes r t k.privateKey ∧ RsaPrivateKeyTlv t key) ∧
      (match k.publicKey, pub with
        | none, none => True
        | some bits, some pk => RsaPubOfBits r bits pk
        | _, _ => False)
  | .ec alg c key =>
      classify k.privateKeyAlgorithm.algorithm = .ec alg ∧ oakOuterCurve k = some c ∧
      ∃ t, Encodes r t k.privateKey ∧ EcPrivateKeyTlv r t key
  | .curve a priv pub =>
      classify k.privateKeyAlgorithm.algorithm = .curve a ∧
      (∃ t, Encodes r t k.privateKey ∧ OctetStr r .universal 4 t priv) ∧
      pub = k.publicKey.map bitsToBytes
  | .other => classify k.privateKeyAlgorithm.algorithm = .unknown

/-- A OneAsymmetricKey: its fields and the key they carry. -/
structure OneAsymmetricKey where
  raw : RawOak
  material : KeyMaterial

/-- A SET OF denotes an unordered collection: two readings with the same
components in another order mean the same thing (X.680 SET OF). -/
def AttrsEquiv : Option (List Attribute) → Option (List Attribute) → Prop
  | none, none => True
  | some xs, some ys =>
      ∃ zs, zs.Perm ys ∧
        List.Forall₂ (fun a b => a.attrType = b.attrType ∧ a.values.Perm b.values) xs zs
  | _, _ => False

def OneAsymmetricKey.Equiv (a b : OneAsymmetricKey) : Prop :=
  a.raw.version = b.raw.version ∧
  a.raw.privateKeyAlgorithm = b.raw.privateKeyAlgorithm ∧
  a.raw.privateKey = b.raw.privateKey ∧
  AttrsEquiv a.raw.attributes b.raw.attributes ∧
  a.raw.publicKey = b.raw.publicKey ∧
  a.raw.extensions = b.raw.extensions ∧
  a.material = b.material

/-! ## 9. Formats and conformance -/

/-- A format: which octets denote which value, and which error codes a decoder
may report for an input (`must`: a MUST rule is broken; `may`: a check the
RFCs leave to the implementation fails). -/
structure Format (V : Type) where
  denotes : Rules → Bytes → V → Prop
  must : Rules → Bytes → Error → Prop
  may : Rules → Bytes → Error → Prop
  equiv : V → V → Prop

/-- Breaks no MUST rule: a decoder may accept it with this value. -/
def Format.Acceptable {V : Type} (F : Format V) (r : Rules) (b : Bytes) (v : V) : Prop :=
  F.denotes r b v ∧ ∀ e, ¬ F.must r b e

/-- Passes every check: a decoder must accept it with this value. -/
def Format.Valid {V : Type} (F : Format V) (r : Rules) (b : Bytes) (v : V) : Prop :=
  F.Acceptable r b v ∧ ∀ e, ¬ F.may r b e

/-- A conforming decoder for rules `r`. It accepts only acceptable input with
its meaning, rejects only with a permitted code, and accepts all valid input.
Input breaking a MUST rule has no acceptable reading, so it is rejected. -/
structure Format.Decoder {V : Type} (F : Format V) (r : Rules) (dec : Bytes → Except Error V) :
    Prop where
  ok_sound : ∀ b v, dec b = .ok v → ∃ v', F.Acceptable r b v' ∧ F.equiv v v'
  error_sound : ∀ b e, dec b = .error e → F.must r b e ∨ F.may r b e
  complete : ∀ b v, F.Valid r b v → ∃ v', dec b = .ok v' ∧ F.equiv v' v

/-- MAY rejections a generator is free to trigger: an algorithm outside the
scope and the compressed point form (RFC 5480 2.2 allows it). All others
mark output the RFCs forbid: a missing ECPrivateKey parameters field (RFC 5915
Section 3, MUST include), an invalid key or mismatched public key (the
fields' meanings, RFC 8017 A.1.2, RFC 5915 Section 3, RFC 5958 Section 2),
undefined components. -/
def generatorMayTrigger : Error → Prop
  | .unsupportedAlgorithm => True
  | .unsupportedPointFormat => True
  | _ => False

/-- A generator writing value `v` as `b` under rules `r` conforms: `b`
denotes `v`, breaks no MUST rule, and fails no check except those listed in
`generatorMayTrigger`. -/
def Format.Generated {V : Type} (F : Format V) (r : Rules) (v : V) (b : Bytes) : Prop :=
  F.denotes r b v ∧ (∀ e, ¬ F.must r b e) ∧ (∀ e, F.may r b e → generatorMayTrigger e)

/-! ### The formats -/

/-- OneAsymmetricKey / PrivateKeyInfo (RFC 5958 Section 2, RFC 5208
Section 5). -/
def oneAsymmetricKey (km : KeyMath) : Format OneAsymmetricKey where
  denotes r b v := ∃ t, Encodes r t b ∧ OakTlv r t v.raw ∧ MaterialOf r v.raw v.material
  must r b e := LayerMust r (OakTlv r) (OakMust r) b e
  may r b e := LayerMay r (OakTlv r) (OakMay km r) b e
  equiv := OneAsymmetricKey.Equiv

/-- AsymmetricKeyPackage (RFC 5958 Section 2). -/
def asymmetricKeyPackage (km : KeyMath) : Format (List OneAsymmetricKey) where
  denotes r b vs := ∃ t ts, Encodes r t b ∧ t = .cons .universal 16 ts ∧
    List.Forall₂ (fun x v => OakTlv r x v.raw ∧ MaterialOf r v.raw v.material) ts vs
  must r b e := LayerMust r (PackageTlv r)
    (fun ks e => (e = .emptyPackage ∧ ks = []) ∨ ∃ k ∈ ks, OakMust r k e) b e
  may r b e := LayerMay r (PackageTlv r) (fun ks e => ∃ k ∈ ks, OakMay km r k e) b e
  equiv := List.Forall₂ OneAsymmetricKey.Equiv

/-- EncryptedPrivateKeyInfo (RFC 5958 Section 3, RFC 5208 Section 6). The
encryption algorithm set is open (KeyEncryptionAlgorithms, "Extensible");
these RFCs put no rule on the outer value beyond its syntax. -/
def encryptedPrivateKeyInfo : Format EncryptedPrivateKeyInfo where
  denotes r b v := ∃ t, Encodes r t b ∧ EpkiTlv r t v
  must r b e := LayerMust r (EpkiTlv r) (fun _ _ => False) b e
  may _ _ _ := False
  equiv := (· = ·)

/-- A key-encryption algorithm's decryption (RFC 8018 and others; outside
these RFCs). -/
structure Decryption where
  decrypt : AlgId → Bytes → Option Bytes

/-- RFC 5958 Section 3: encryptedData is the encryption of the encoded
PrivateKeyInfo; "receivers MUST support BER", so the plaintext is read as BER
(which includes DER). -/
def EncryptedHolds (km : KeyMath) (dec : Decryption) (v : EncryptedPrivateKeyInfo)
    (k : OneAsymmetricKey) : Prop :=
  ∃ pt, dec.decrypt v.encryptionAlgorithm v.encryptedData = some pt ∧
    (oneAsymmetricKey km).Acceptable .ber pt k

/-- ECPrivateKey on its own (RFC 5915 Sections 3 and 4) with its curve. -/
structure EcKeyValue where
  key : EcPrivateKey
  curve : Curve

def ecPrivateKey (km : KeyMath) : Format EcKeyValue where
  denotes r b v := ∃ t, Encodes r t b ∧ EcPrivateKeyTlv r t v.key ∧
    ecKeyCurve .standalone v.key = some v.curve
  must r b e := LayerMust r (EcPrivateKeyTlv r) (EcKeyMust .standalone) b e
  may r b e := LayerMay r (EcPrivateKeyTlv r) (EcKeyMay km .standalone) b e
  equiv a b := a.key = b.key ∧ a.curve = b.curve

/-- RSAPrivateKey on its own (RFC 8017 A.1.2). -/
def rsaPrivateKey : Format RsaPrivateKey where
  denotes r b v := ∃ t, Encodes r t b ∧ RsaPrivateKeyTlv t v
  must r b e := LayerMust r RsaPrivateKeyTlv RsaKeyMust b e
  may r b e := LayerMay r RsaPrivateKeyTlv RsaKeyMay b e
  equiv := (· = ·)

/-- RSAPublicKey on its own (RFC 8017 A.1.1); a decoder may check it against
Section 3.1. -/
def rsaPublicKey : Format RsaPublicKey where
  denotes r b v := ∃ t, Encodes r t b ∧ RsaPublicKeyTlv t v
  must r b e := LayerMust r RsaPublicKeyTlv (fun _ _ => False) b e
  may r b e := LayerMay r RsaPublicKeyTlv (fun k e => e = .invalidKey ∧ ¬ k.MathValid) b e
  equiv := (· = ·)

/-! ### Generator rules beyond validity -/

/-- RFC 5958 Section 7.1: "The PKCS #8 object inside this media type MUST be
DER-encoded PrivateKeyInfo." -/
def Pkcs8MediaType (km : KeyMath) (v : OneAsymmetricKey) (b : Bytes) : Prop :=
  (oneAsymmetricKey km).Generated .der v b

/-- The SHOULD rules for a generator of OneAsymmetricKey: DER (RFC 5958
Section 2); version v1 when publicKey is absent (Section 2, "version is set
to v1"; Appendix A, "else the version should be v1"); and for an EC key, the
ECPrivateKey publicKey field (RFC 5915 Section 3, "SHOULD always include")
and DER for the ECPrivateKey (Section 4), which `Rules.der` covers since the
inner encoding uses the same rules. -/
def OakRecommended (r : Rules) (v : OneAsymmetricKey) : Prop :=
  r = .der ∧ (v.raw.publicKey = none → v.raw.version = 0) ∧
  ∀ alg c key, v.material = .ec alg c key → key.publicKey ≠ none

/-- RFC 5915 Sections 3 and 4 for a stand-alone ECPrivateKey. -/
def EcRecommended (r : Rules) (v : EcKeyValue) : Prop :=
  r = .der ∧ v.key.publicKey ≠ none

/-- RFC 5958 Sections 2 and 3: generators SHOULD use DER. -/
def PackageRecommended (r : Rules) : Prop := r = .der

def EncryptedRecommended (r : Rules) : Prop := r = .der

end Keys
