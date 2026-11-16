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
  RSAPrivateKey (A.1.2), with the meaning of every field from Section 3;
  id-RSASSA-PSS and RSASSA-PSS-params (A.2.3), HashAlgorithm and
  MaskGenAlgorithm (A.2.1), the hash identifiers and their parameters
  (B.1), and the ASN.1 module (Appendix C, `DEFINITIONS EXPLICIT TAGS`).
* RFC 8410: X25519, X448, Ed25519 and Ed448 identifiers (Section 3) and the
  private key format (Section 7, CurvePrivateKey).
* RFC 4055 Sections 1.2, 3.1 and 3.3, with RFC 5756 Section 2 (which
  replaces paragraphs of RFC 4055 Section 3 but leaves 3.1 and 3.3 in
  force): what an id-RSASSA-PSS key means, when its parameters may be
  absent, and how present key parameters constrain the signatures made with
  the key. RFC 8446 Section 4.2.3 points to RFC 5756 for the RSASSA-PSS key
  OID.
* Referenced by those for the parts they delegate: RFC 5480 Sections 2.1.1,
  2.1.1.1, 2.1.2 and 2.2 (EC algorithm identifiers, named curves, ECPoint),
  RFC 5911 (the `Attribute` type RFC 5958 imports), ITU-T X.690 (BER and
  DER), RFC 7748 Sections 5 and 6 and RFC 8032 Sections 5.1.5 and 5.2.5 (key
  lengths for the four curve25519/curve448 algorithms), SEC 1 Section 2.3.3
  (ECPoint lengths, via RFC 5480 Section 2.2).

## Scope

The formats a Fictionet TLS or SSH stack reads and writes for its keys:

1. OneAsymmetricKey / PrivateKeyInfo, version v1 and v2, for these
   algorithms: rsaEncryption; id-RSASSA-PSS (RFC 8017 A.2.3, with its
   RSASSA-PSS-params present or absent, RFC 4055 Section 3.1; TLS 1.3 signs
   with such keys, RFC 8446 Section 4.2.3 rsa_pss_pss_*); id-ecPublicKey, id-ecDH and id-ecMQV on the
   named curves secp256r1, secp384r1 and secp521r1; id-X25519, id-X448,
   id-Ed25519 and id-Ed448. Any other algorithm, and an EC algorithm on
   any other named curve, is decoded as opaque key material or rejected
   (both are allowed, see `OakMay`).
2. AsymmetricKeyPackage.
3. EncryptedPrivateKeyInfo (the outer syntax; see what is left out below).
4. ECPrivateKey on its own (RFC 5915 Section 4, the ".der" storage format)
   and inside PrivateKeyInfo.
5. RSAPrivateKey on its own and inside PrivateKeyInfo.
6. RSAPublicKey on its own and inside the publicKey field of
   OneAsymmetricKey.

Encoding rules: both DER and BER are specified (`Rules`). RFC 5958 Sections 2
and 3: generators SHOULD use DER and "receivers MUST support BER [X.690],
which also includes DER". So a receiver of OneAsymmetricKey,
AsymmetricKeyPackage or EncryptedPrivateKeyInfo conforms only as a BER
decoder (`OakReceiver`, `PackageReceiver`, `EpkiReceiver`). RFC 5958
Section 7.1: an application/pkcs8 object MUST be DER (a generator rule,
`Pkcs8MediaType`). RFC 5915 Section 4: generators SHOULD use DER, receivers
SHOULD be prepared to handle BER and DER, so a stand-alone ECPrivateKey
decoder may be judged under DER or BER (`EcKeyReceiver`).

The privateKey OCTET STRING contents and the publicKey BIT STRING contents
are octets inside a string value, not part of the outer encoding, so the
outer rules (for instance the DER of RFC 5958 Section 7.1) do not reach
them. RFC 5208 Section 5: for an RSA key "the contents are a BER encoding of
a value of type RSAPrivateKey". The spec reads every inner encoding as BER
(which includes DER). For an inner ECPrivateKey, RFC 5915 Section 4 makes
BER handling a SHOULD: a receiver may reject an inner ECPrivateKey that is
not DER (`OakMay`), and a generator SHOULD write it in DER
(`OakRecommended`). The privateKeyAlgorithm parameters (the RSASSA-PSS
parameters included) are part of the outer encoding and follow its rules.

## Where the sources disagree

Two RSASSA-PSS points, each resolved in one place and explained there.

* Absent id-RSASSA-PSS parameters on a key. RFC 8017 Appendix C: "When
  id-RSASSA-PSS is used in an AlgorithmIdentifier, the parameters MUST be
  present and MUST be RSASSA-PSS-params." RFC 4055 Section 3.1: "The
  parameters may be either absent or present when used as subject public
  key information. The parameters MUST be present when used in the
  algorithm identifier associated with a signature value." RFC 4055
  Section 3.3 gives an absent-parameters key its own meaning (scenario 2,
  "no parameter validation is needed"), and RFC 5756 Section 2 keeps
  absence allowed for end-entity keys ("MAY include the RSASSA-PSS-params
  structure"). RFC 4055 is the Standards Track profile that addresses keys
  specifically, so the spec follows it: a key's parameters may be absent
  (`AlgMust`, `KeyMaterial.rsaPss`).
* The saltLength default. RFC 8017 A.2.3 ASN.1: `saltLength [2] INTEGER
  DEFAULT 20`; its prose: "For a given hashAlgorithm, the default value of
  saltLength is the octet length of the hash value." The spec reads an
  absent saltLength as 20 (`PssParamsTlv`); the reasons are there.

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
  spec does state (`.algorithmParameters`). RFC 5480 Section 2.1.1 allows
  any namedCurve OID and puts no receiver rule on unlisted curves, and
  RFC 5958 leaves PrivateKeyAlgorithms open, so a decoder may reject a key
  on another named curve or another algorithm (`.unsupportedCurve`,
  `.unsupportedAlgorithm`, both MAY) or return it as opaque material
  (`KeyMaterial.other`; a stand-alone ECPrivateKey with no curve,
  `EcKeyValue.curve = none`). The ECPrivateKey rules that do not depend
  on the curve (RFC 5915 Section 3) still hold for such keys.
* The other RFC 8017 Appendix A.2 identifiers used as key algorithms:
  id-RSAES-OAEP and the PKCS #1 v1.5 signature OIDs (md2WithRSAEncryption
  to sha512-256WithRSAEncryption). Reason: RFC 8017 A.2 defines them as
  scheme identifiers ("object identifiers for the encryption and signature
  schemes"), and TLS 1.3 (RFC 8446 Section 4.2.3) and SSH key types name RSA
  keys only by rsaEncryption and id-RSASSA-PSS. They are `.unknown` here
  (opaque or rejected).
* Version numbers other than v1 and v2. Reason: the RFCs define no
  components for them, and Version is extensible (`(v1, ..., v2)` in
  RFC 5958 Appendix A, `(v1,...)` in RFC 5208 Appendix A), so the RFCs do
  not require a receiver to reject them; a decoder may (`OakMay`).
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
...`). RFC 5915 Appendix A is `DEFINITIONS EXPLICIT TAGS` (module
`id-mod-ecprivateKey(65)`, importing ECParameters and NamedCurve from
RFC 5912 PKIXAlgs-2009), so `[0]` and `[1]` in ECPrivateKey wrap a complete
inner encoding. -/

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
/-- RFC 8017 A.2.3: `id-RSASSA-PSS ::= { pkcs-1 10 }`, 1.2.840.113549.1.1.10. -/
def oidRsassaPss : Oid := ⟨[1, 2, 840, 113549, 1, 1, 10]⟩
/-- RFC 8017 B.2.1 and Appendix C: `id-mgf1 ::= { pkcs-1 8 }`. -/
def oidMgf1 : Oid := ⟨[1, 2, 840, 113549, 1, 1, 8]⟩

/-- The hash functions of OAEP-PSSDigestAlgorithms (RFC 8017 A.2.1). -/
inductive Digest
  | sha1
  | sha224
  | sha256
  | sha384
  | sha512
  | sha512_224
  | sha512_256
  deriving DecidableEq, Repr

/-- RFC 8017 B.1 and Appendix C: id-sha1 is 1.3.14.3.2.26; the SHA-2
identifiers are 2.16.840.1.101.3.4.2.x with x = 4 (SHA-224), 1 (SHA-256),
2 (SHA-384), 3 (SHA-512), 5 (SHA-512/224), 6 (SHA-512/256). -/
def Digest.oid : Digest → Oid
  | .sha1 => ⟨[1, 3, 14, 3, 2, 26]⟩
  | .sha224 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 4]⟩
  | .sha256 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 1]⟩
  | .sha384 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 2]⟩
  | .sha512 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 3]⟩
  | .sha512_224 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 5]⟩
  | .sha512_256 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 6]⟩

def allDigests : List Digest := [.sha1, .sha224, .sha256, .sha384, .sha512, .sha512_224, .sha512_256]

/-- A NULL value as a tree. -/
def nullTlv : Tlv := .prim .universal 5 []

/-- RFC 8017 A.2.1: the default hash, `sha1 HashAlgorithm ::= { algorithm
id-sha1, parameters SHA1Parameters : NULL }`. -/
def sha1Default : AlgId := ⟨Digest.sha1.oid, some nullTlv⟩

/-- RFC 8017 A.2.1: the default mask generation function, `mgf1SHA1 ::= {
algorithm id-mgf1, parameters HashAlgorithm : sha1 }`; the parameters value
is the AlgorithmIdentifier `sha1` as a tree. -/
def mgf1Sha1Default : AlgId :=
  ⟨oidMgf1, some (.cons .universal 16 [.prim .universal 6 Digest.sha1.oid.content, nullTlv])⟩

/-- RFC 8017 A.2.3: RSASSA-PSS-params, every field with its DEFAULT applied
when absent. -/
structure PssParams where
  hashAlgorithm : AlgId
  maskGenAlgorithm : AlgId
  saltLength : Int
  trailerField : Int

/-- One component of a SEQUENCE with `DEFAULT` under the explicit tag
`[n]` (RFC 8017 Appendix C is `DEFINITIONS EXPLICIT TAGS`, so `[n]` is a
constructed context-specific encoding wrapping the complete inner encoding).
Absent: the value is the default. Present: the inner encoding gives the value;
under DER a value equal to its default MUST be omitted (X.690 11.5), under
BER it may be present (X.690 8.1, no such rule). -/
def DefaultComp {α : Type} (r : Rules) (n : Nat) (inner : Tlv → α → Prop) (dflt : α)
    (part : List Tlv) (v : α) : Prop :=
  (part = [] ∧ v = dflt) ∨
  (∃ x, part = [.cons .contextSpecific n [x]] ∧ inner x v ∧ (r = .der → v ≠ dflt))

/-- RFC 8017 A.2.3: `RSASSA-PSS-params ::= SEQUENCE { hashAlgorithm [0]
HashAlgorithm DEFAULT sha1, maskGenAlgorithm [1] MaskGenAlgorithm DEFAULT
mgf1SHA1, saltLength [2] INTEGER DEFAULT 20, trailerField [3] TrailerField
DEFAULT trailerFieldBC }`, with `TrailerField ::= INTEGER {
trailerFieldBC(1) }`.

The saltLength default. RFC 8017 A.2.3 states it twice and the two
statements disagree: the ASN.1 says `DEFAULT 20`, the prose says "For a
given hashAlgorithm, the default value of saltLength is the octet length of
the hash value." The spec reads an absent saltLength as 20, for three
reasons. (1) An encoding is read through its ASN.1 type: under X.680 a
component with `DEFAULT` that is left out of the encoding has the default
value, and that value is one fixed value of the component's type; it cannot
depend on another field. (2) RFC 4055 Section 3.1, the Standards Track
profile for these keys, has the same `saltLength [2] INTEGER DEFAULT 20`,
spells out the all-defaults value as `{sha1Identifier, mgf1SHA1Identifier,
20, 1}`, and calls the hash length "the recommended value of saltLength",
not the default. (3) The two readings agree whenever hashAlgorithm is the
default SHA-1, whose hash is 20 octets; they differ only for an absent
saltLength next to another hash, and only the ASN.1 reading is a statement
about the encoding. -/
def PssParamsTlv (r : Rules) (t : Tlv) (p : PssParams) : Prop :=
  ∃ a b c d, t = .cons .universal 16 (a ++ b ++ c ++ d) ∧
    DefaultComp r 0 AlgIdTlv sha1Default a p.hashAlgorithm ∧
    DefaultComp r 1 AlgIdTlv mgf1Sha1Default b p.maskGenAlgorithm ∧
    DefaultComp r 2 UInt 20 c p.saltLength ∧
    DefaultComp r 3 UInt 1 d p.trailerField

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

/-- ECParameters that are a namedCurve OID (RFC 5480 Section 2.1.1) naming a
curve outside the scope. -/
def OtherNamedCurve (params : Option Tlv) : Prop :=
  ∃ p o, params = some p ∧ OidTlv p o ∧ ∀ c : Curve, o ≠ c.oid

/-- ECParameters that are a namedCurve OID, any curve. -/
def NamedCurveParams (params : Option Tlv) : Prop := ∃ p o, params = some p ∧ OidTlv p o

/-- Two ECParameters that name different curves. -/
def NamedCurvesDiffer (a b : Option Tlv) : Prop :=
  ∃ p q o o', a = some p ∧ b = some q ∧ OidTlv p o ∧ OidTlv q o' ∧ o ≠ o'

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
  | rsaPss
  | ec (a : EcAlg)
  | curve (a : CurveAlg)
  | unknown
  deriving DecidableEq

def classify (o : Oid) : AlgClass :=
  if o = oidRsaEncryption then .rsa
  else if o = oidRsassaPss then .rsaPss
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
  RFC 5915 Section 3, RFC 8017 A.1.2). A MUST for ECPrivateKey and
  RSAPrivateKey, whose Version types have no extension marker; a MAY for
  OneAsymmetricKey, whose Version is extensible. -/
  | unsupportedVersion
  /-- OneAsymmetricKey version v1 with publicKey present (RFC 5958
  Section 2). -/
  | versionMismatch
  /-- RSAPrivateKey: version 0 with otherPrimeInfos, version 1 without, or an
  empty otherPrimeInfos (RFC 8017 A.1.2). -/
  | rsaOtherPrimes
  /-- Algorithm parameters break the algorithm's rule (RFC 8017 A.1, A.2.1,
  A.2.3, B.1 and Appendix C, RFC 5480 Section 2.1.1, RFC 8410 Section 3,
  RFC 5915 Section 3). -/
  | algorithmParameters
  /-- A private-key algorithm outside the scope (MAY reject). -/
  | unsupportedAlgorithm
  /-- RSASSA-PSS parameters naming a hash function outside
  OAEP-PSSDigestAlgorithms or a mask generation function other than id-mgf1
  (RFC 8017 A.2.1 and A.2.3). Both sets end in an extension marker
  ("Allows for future expansion"), so a receiver may reject or accept; a
  generator of this version must not produce it. -/
  | unsupportedDigest
  /-- A named curve outside the scope (MAY reject: RFC 5480 Section 2.1.1
  allows any namedCurve OID). -/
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

/-! ### RSASSA-PSS parameters (RFC 8017 A.2.1, A.2.3, B.1) -/

/-- The listed hash function an AlgorithmIdentifier names, if any. -/
def digestOf (a : AlgId) : Option Digest := allDigests.find? (fun d => decide (a.algorithm = d.oid))

/-- RFC 8017 B.1: the parameters of id-sha1 ... id-sha512/256 "should
generally be omitted, but if present, it shall have a value of type NULL",
and "implementations MUST accept AlgorithmIdentifier values both without
parameters and with NULL parameters". -/
def HashParamsOk (a : AlgId) : Prop := a.parameters = none ∨ a.parameters = some nullTlv

/-- The hash function inside id-mgf1 parameters: RFC 8017 A.2.1, "The
parameters field associated with id-mgf1 SHALL be an algorithm ID with an OID
in the set OAEP-PSSDigestAlgorithms"; Appendix C, "When id-mgf1 is used in an
AlgorithmIdentifier, the parameters MUST be present and MUST be a
HashAlgorithm". -/
def Mgf1HashOf (m : AlgId) (h : AlgId) : Prop := ∃ p, m.parameters = some p ∧ AlgIdTlv p h

def PssMust (p : PssParams) : Error → Prop
  | .algorithmParameters =>
      -- hashAlgorithm: B.1 parameters rule for the listed hashes.
      (digestOf p.hashAlgorithm ≠ none ∧ ¬ HashParamsOk p.hashAlgorithm) ∨
      -- maskGenAlgorithm id-mgf1: parameters present and a HashAlgorithm,
      -- itself under the B.1 parameters rule.
      (p.maskGenAlgorithm.algorithm = oidMgf1 ∧ ¬ ∃ h, Mgf1HashOf p.maskGenAlgorithm h) ∨
      (p.maskGenAlgorithm.algorithm = oidMgf1 ∧
        ∃ h, Mgf1HashOf p.maskGenAlgorithm h ∧ digestOf h ≠ none ∧ ¬ HashParamsOk h) ∨
      -- saltLength "is the octet length of the salt": a negative value is
      -- no length.
      p.saltLength < 0 ∨
      -- trailerField "SHALL be 1 for this version of the document ... Other
      -- trailer fields ... are not supported".
      p.trailerField ≠ 1
  | _ => False

def PssMay (p : PssParams) : Error → Prop
  -- hashAlgorithm "SHALL be an algorithm ID with an OID in the set
  -- OAEP-PSSDigestAlgorithms"; maskGenAlgorithm "SHALL be an algorithm ID
  -- with an OID in the set PKCS1MGFAlgorithms, which for this version SHALL
  -- consist of id-mgf1". Both sets are extensible.
  | .unsupportedDigest =>
      digestOf p.hashAlgorithm = none ∨
      p.maskGenAlgorithm.algorithm ≠ oidMgf1 ∨
      (∃ h, Mgf1HashOf p.maskGenAlgorithm h ∧ digestOf h = none)
  | _ => False

/-- MUST rules on privateKeyAlgorithm, whose parameters are read under the
outer rules `r`. -/
def AlgMust (r : Rules) (a : AlgId) : Error → Prop
  | .algorithmParameters =>
      match classify a.algorithm with
      -- RFC 8017 A.1: the parameters "SHALL have a value of type NULL";
      -- Appendix C (comment on rsaEncryption): "the parameters MUST be
      -- present and MUST be NULL".
      | .rsa => ¬ ∃ p, a.parameters = some p ∧ NullTlv p
      -- RFC 4055 Section 3.1: "the parameters MUST employ the
      -- RSASSA-PSS-params syntax" and, for a key, "may be either absent or
      -- present" (RFC 8017 Appendix C's "MUST be present" yields to it for
      -- keys; see the header). RFC 8017 A.2.3: present parameters "SHALL
      -- have a value of type RSASSA-PSS-params"; then the rules on each
      -- field.
      | .rsaPss =>
          (∃ p, a.parameters = some p ∧ ¬ ∃ pp, PssParamsTlv r p pp) ∨
          (∃ p pp, a.parameters = some p ∧ PssParamsTlv r p pp ∧ PssMust pp .algorithmParameters)
      -- RFC 5480 2.1.1 and 2.1.2: ECParameters "MUST always be present";
      -- only namedCurve; implicitCurve and specifiedCurve "MUST NOT be used".
      | .ec _ => a.parameters = none ∨ ∃ p, a.parameters = some p ∧ ¬ ∃ o, OidTlv p o
      -- RFC 8410 Section 3: "For all of the OIDs, the parameters MUST be absent."
      | .curve _ => a.parameters ≠ none
      | .unknown => False
  | _ => False

/-- RFC 5958 Appendix A: PrivateKeyAlgorithms is an open set ("for local
profiles"); a decoder may reject an algorithm it does not support. RFC 5480
Section 2.1.1: namedCurve is any OBJECT IDENTIFIER and Section 2.1.1.1 lists
more curves than the scope, with no receiver rule on unlisted ones; a decoder
may reject a curve it does not support. -/
def AlgMay (r : Rules) (a : AlgId) : Error → Prop
  | .unsupportedAlgorithm => classify a.algorithm = .unknown
  | .unsupportedCurve => (∃ x, classify a.algorithm = .ec x) ∧ OtherNamedCurve a.parameters
  | .unsupportedDigest =>
      classify a.algorithm = .rsaPss ∧
      ∃ p pp, a.parameters = some p ∧ PssParamsTlv r p pp ∧ PssMay pp .unsupportedDigest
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

/-- Where an ECPrivateKey is read: on its own, or inside PrivateKeyInfo with
the privateKeyAlgorithm parameters (the ECParameters there, if any). -/
inductive EcCtx
  | standalone
  | inPkcs8 (outer : Option Tlv)

/-- The ECParameters that name the key's curve: its own, else the
privateKeyAlgorithm's. -/
def ecKeyParams (ctx : EcCtx) (k : EcPrivateKey) : Option Tlv :=
  match k.parameters, ctx with
  | some p, _ => some p
  | none, .inPkcs8 o => o
  | none, .standalone => none

/-- The curve of the key, if it is one in scope. -/
def ecKeyCurve (ctx : EcCtx) (k : EcPrivateKey) : Option Curve := curveOfParams (ecKeyParams ctx k)

def EcKeyMust (ctx : EcCtx) (k : EcPrivateKey) : Error → Prop
  -- "version ... SHALL be set to ecPrivkeyVer1 ... one (1)"; the type is
  -- INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1), with no extension marker.
  | .unsupportedVersion => k.version ≠ 1
  -- "only the namedCurve CHOICE is permitted".
  | .algorithmParameters => ∃ p, k.parameters = some p ∧ ¬ ∃ o, OidTlv p o
  -- "implementations that conform to this document MUST always include the
  -- parameters field". Without them and without a named curve from the
  -- privateKeyAlgorithm the key has no curve.
  | .missingParameters =>
      k.parameters = none ∧ (ctx = .standalone ∨ ∃ o, ctx = .inPkcs8 o ∧ ¬ NamedCurveParams o)
  -- The parameters are "the elliptic curve domain parameters associated to the
  -- private key"; two different curves for one key cannot both be.
  | .curveMismatch => ∃ o, ctx = .inPkcs8 o ∧ NamedCurvesDiffer k.parameters o
  -- privateKey "is an octet string of length ceiling (log2(n)/8)".
  | .privateKeyLength => ∃ c, ecKeyCurve ctx k = some c ∧ k.privateKey.length ≠ c.privateKeyLength
  | e => ∃ bits, k.publicKey = some bits ∧ EcPublicMust (ecKeyCurve ctx k) bits e

def EcKeyMay (km : KeyMath) (ctx : EcCtx) (k : EcPrivateKey) : Error → Prop
  -- Inside PrivateKeyInfo the curve is known from privateKeyAlgorithm; the
  -- ASN.1 marks parameters OPTIONAL and the MUST binds the generator, so a
  -- receiver may accept or reject.
  | .missingParameters => k.parameters = none ∧ ∃ o, ctx = .inPkcs8 o ∧ NamedCurveParams o
  -- RFC 5915 Section 3 takes ECParameters from RFC 5480, whose namedCurve is
  -- any OBJECT IDENTIFIER (Section 2.1.1); a decoder may reject a curve it
  -- does not support.
  | .unsupportedCurve => OtherNamedCurve (ecKeyParams ctx k)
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
OneAsymmetricKey is an RSAPublicKey in a whole number of octets. The same
holds for id-RSASSA-PSS keys (RFC 8446 Section 4.2.3: "RSASSA-PSS algorithms
with public key OID RSASSA-PSS"; RFC 8017 Section 3.1 defines one RSA public
key form). The contents are read as BER (see the header). -/
def RsaPubOfBits (bits : List Bool) (pk : RsaPublicKey) : Prop :=
  bits.length % 8 = 0 ∧ ∃ t, Encodes .ber t (bitsToBytes bits) ∧ RsaPublicKeyTlv t pk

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

/-- RFC 5915 Section 4 for an ECPrivateKey inside privateKey: generators
SHOULD use DER and receivers "SHOULD be prepared to handle BER", so a receiver
may reject an inner ECPrivateKey that is BER but not DER. -/
def EcInnerDer (b : Bytes) : Prop := ∃ t ek, Encodes .der t b ∧ EcPrivateKeyTlv .der t ek

def OakMust (r : Rules) (k : RawOak) (e : Error) : Prop :=
  -- "If publicKey is present, then version is set to v2"; Appendix A: "If any
  -- items tagged as version 2 are used, the version must be v2".
  (e = .versionMismatch ∧ k.version = 0 ∧ k.publicKey ≠ none) ∨
  AlgMust r k.privateKeyAlgorithm e ∨
  match classify k.privateKeyAlgorithm.algorithm with
  | .rsa | .rsaPss =>
      -- privateKey holds "a BER encoding of a value of type RSAPrivateKey"
      -- (RFC 5208 Section 5; RFC 8017 A.1 names PKCS #8 as an intended use of
      -- RSAPrivateKey, the one RSA private key syntax it defines).
      LayerMust .ber RsaPrivateKeyTlv RsaKeyMust k.privateKey e ∨
      (e = .publicKeyFormat ∧ ∃ bits, k.publicKey = some bits ∧ ¬ ∃ pk, RsaPubOfBits bits pk)
  | .ec _ =>
      -- privateKey holds an ECPrivateKey (RFC 5915 Section 1 b).
      LayerMust .ber (EcPrivateKeyTlv .ber) (EcKeyMust (.inPkcs8 k.privateKeyAlgorithm.parameters)) k.privateKey e ∨
      (∃ bits, k.publicKey = some bits ∧ EcPublicMust (oakOuterCurve k) bits e)
  | .curve a =>
      -- privateKey holds the octets of a CurvePrivateKey (RFC 8410 Section 7).
      LayerMust .ber (OctetStr .ber .universal 4) (CurveKeyMust a) k.privateKey e ∨
      (∃ bits, k.publicKey = some bits ∧ CurvePublicMust a bits e)
  | .unknown => False

def OakMay (km : KeyMath) (r : Rules) (k : RawOak) (e : Error) : Prop :=
  AlgMay r k.privateKeyAlgorithm e ∨
  -- Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2) (RFC 5958 Appendix A;
  -- RFC 5208 Appendix A: (v1,...)): only v1 and v2 are defined, but the
  -- constraint is extensible, so a receiver may accept another version or
  -- reject it.
  (e = .unsupportedVersion ∧ k.version ≠ 0 ∧ k.version ≠ 1) ∨
  -- Components beyond publicKey belong to a later version; X.680 extension
  -- handling lets a receiver skip them, and nothing here requires it to.
  (e = .unknownExtension ∧ k.extensions ≠ []) ∨
  match classify k.privateKeyAlgorithm.algorithm with
  | .rsa | .rsaPss =>
      LayerMay .ber RsaPrivateKeyTlv RsaKeyMay k.privateKey e ∨
      -- RFC 5958 Section 2: RSA public keys are included in RSAPrivateKey; a
      -- separate publicKey that differs from (n, e) does not belong to the key.
      (e = .inconsistentKeyPair ∧ ∃ bits pk t rk, k.publicKey = some bits ∧ RsaPubOfBits bits pk ∧
        Encodes .ber t k.privateKey ∧ RsaPrivateKeyTlv t rk ∧
        (pk.modulus ≠ rk.modulus ∨ pk.publicExponent ≠ rk.publicExponent))
  | .ec _ =>
      LayerMay .ber (EcPrivateKeyTlv .ber) (EcKeyMay km (.inPkcs8 k.privateKeyAlgorithm.parameters)) k.privateKey e ∨
      ((e = .tlv ∨ e = .asn1) ∧ (∃ t ek, Encodes .ber t k.privateKey ∧ EcPrivateKeyTlv .ber t ek) ∧
        ¬ EcInnerDer k.privateKey) ∨
      (∃ bits t ek, k.publicKey = some bits ∧ Encodes .ber t k.privateKey ∧ EcPrivateKeyTlv .ber t ek ∧
        EcPublicMay km (oakOuterCurve k) ek.privateKey bits e)
  | .curve a =>
      ∃ bits t key, k.publicKey = some bits ∧ Encodes .ber t k.privateKey ∧
        OctetStr .ber .universal 4 t key ∧ CurvePublicMay km a key bits e
  | .unknown => False

/-! ## 8. Meanings -/

/-- The key a OneAsymmetricKey carries, read by its algorithm. -/
inductive KeyMaterial
  /-- rsaEncryption: the RSAPrivateKey, and the publicKey field read as an
  RSAPublicKey when present. -/
  | rsa (key : RsaPrivateKey) (publicKey : Option RsaPublicKey)
  /-- id-RSASSA-PSS: the RSASSA-PSS parameters (defaults applied) when the
  privateKeyAlgorithm carries them, `none` when they are absent (RFC 4055
  Section 3.1); the RSAPrivateKey; and the publicKey field read as an
  RSAPublicKey when present. What `params` allows is `KeyMaterial.Permits`. -/
  | rsaPss (params : Option PssParams) (key : RsaPrivateKey) (publicKey : Option RsaPublicKey)
  /-- An EC algorithm on curve `curve` (from privateKeyAlgorithm), with the
  ECPrivateKey. -/
  | ec (alg : EcAlg) (curve : Curve) (key : EcPrivateKey)
  /-- An RFC 8410 algorithm: the CurvePrivateKey octets (the private key), and
  the publicKey octets when present. -/
  | curve (alg : CurveAlg) (privateKey : Bytes) (publicKey : Option Bytes)
  /-- An algorithm outside the scope, or an EC algorithm on a named curve
  outside the scope, accepted as opaque octets. -/
  | other

/-- The publicKey field read as an RSAPublicKey. -/
def RsaPubField (k : RawOak) (pub : Option RsaPublicKey) : Prop :=
  match k.publicKey, pub with
  | none, none => True
  | some bits, some pk => RsaPubOfBits bits pk
  | _, _ => False

/-- The key material of `k`. The privateKeyAlgorithm parameters follow the
outer rules `r`; the inner encodings are read as BER (see the header). -/
def MaterialOf (r : Rules) (k : RawOak) : KeyMaterial → Prop
  | .rsa key pub =>
      classify k.privateKeyAlgorithm.algorithm = .rsa ∧
      (∃ t, Encodes .ber t k.privateKey ∧ RsaPrivateKeyTlv t key) ∧ RsaPubField k pub
  | .rsaPss params key pub =>
      classify k.privateKeyAlgorithm.algorithm = .rsaPss ∧
      (match params with
        | none => k.privateKeyAlgorithm.parameters = none
        | some pp => ∃ p, k.privateKeyAlgorithm.parameters = some p ∧ PssParamsTlv r p pp) ∧
      (∃ t, Encodes .ber t k.privateKey ∧ RsaPrivateKeyTlv t key) ∧ RsaPubField k pub
  | .ec alg c key =>
      classify k.privateKeyAlgorithm.algorithm = .ec alg ∧ oakOuterCurve k = some c ∧
      ∃ t, Encodes .ber t k.privateKey ∧ EcPrivateKeyTlv .ber t key
  | .curve a priv pub =>
      classify k.privateKeyAlgorithm.algorithm = .curve a ∧
      (∃ t, Encodes .ber t k.privateKey ∧ OctetStr .ber .universal 4 t priv) ∧
      pub = k.publicKey.map bitsToBytes
  | .other =>
      classify k.privateKeyAlgorithm.algorithm = .unknown ∨
      ((∃ x, classify k.privateKeyAlgorithm.algorithm = .ec x) ∧
        OtherNamedCurve k.privateKeyAlgorithm.parameters)

/-- Two HashAlgorithm values name the same hash: equal, or the same listed
hash with absent or NULL parameters, which RFC 8017 B.1 makes equivalent
("implementations MUST accept AlgorithmIdentifier values both without
parameters and with NULL parameters"; RFC 4055 Section 3.1, MGF1: "an
(optional) parameter of NULL"). -/
def HashSame (a b : AlgId) : Prop :=
  a = b ∨ ∃ d, digestOf a = some d ∧ digestOf b = some d ∧ HashParamsOk a ∧ HashParamsOk b

/-- Two MaskGenAlgorithm values name the same function: equal, or both
id-mgf1 over the same hash (`HashSame`). -/
def MgfSame (m n : AlgId) : Prop :=
  m = n ∨
  (m.algorithm = oidMgf1 ∧ n.algorithm = oidMgf1 ∧
    ∃ h h', Mgf1HashOf m h ∧ Mgf1HashOf n h' ∧ HashSame h h')

/-- RFC 4055 Section 3.3 scenario 3: with key parameters `k` present, "all
parameters in the signature structure algorithm identifier MUST match the
parameters in the key structure algorithm identifier except the saltLength
field. The saltLength field in the signature parameters MUST be greater or
equal to that in the key parameters field." Both sides have their defaults
applied (RFC 4055 Section 3.1: an absent field and its default value
explicitly present mean the same). -/
def PssParamsAllow (k sig : PssParams) : Prop :=
  HashSame k.hashAlgorithm sig.hashAlgorithm ∧
  MgfSame k.maskGenAlgorithm sig.maskGenAlgorithm ∧
  sig.trailerField = k.trailerField ∧
  k.saltLength ≤ sig.saltLength

/-- A use of an RSA key: an RSASSA-PSS signature with the given parameters
(defaults applied), or any other RSA scheme (RSAES-OAEP, RSAES-PKCS1-v1_5,
RSASSA-PKCS1-v1_5). -/
inductive RsaUse
  | pssSignature (sig : PssParams)
  | otherScheme

/-- What a key's algorithm identifier allows it to be used for.
RFC 4055 Section 1.2: rsaEncryption is used "when the RSA private key owner
does not wish to limit the use of the public key", and id-RSASSA-PSS when the
owner "wishes to limit the use of the public key exclusively to RSASSA-PSS";
RFC 5958 Section 2: privateKeyAlgorithm "identifies the private-key
algorithm", so the same identifier states the same limit on the key pair.
RFC 4055 Section 3.3: for an rsaEncryption key (scenario 1) and an
id-RSASSA-PSS key without parameters (scenario 2) "no parameter validation is
needed"; for an id-RSASSA-PSS key with parameters (scenario 3) every
signature's parameters must satisfy `PssParamsAllow`. A non-RSA key allows no
RSA use. -/
def KeyMaterial.Permits : KeyMaterial → RsaUse → Prop
  | .rsa _ _, _ => True
  | .rsaPss none _ _, .pssSignature _ => True
  | .rsaPss (some k) _ _, .pssSignature sig => PssParamsAllow k sig
  | .rsaPss _ _ _, .otherScheme => False
  | _, _ => False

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
scope, a named curve outside the scope (RFC 5480 2.1.1 allows any
namedCurve), the compressed point form (RFC 5480 2.2 allows it), and an inner
ECPrivateKey in BER that is not DER (RFC 5915 Section 4 makes DER a SHOULD;
`.tlv` and `.asn1` are MAY codes only through that rule). All others mark
output the RFCs forbid: a missing ECPrivateKey parameters field (RFC 5915
Section 3, MUST include), an invalid key or mismatched public key (the
fields' meanings, RFC 8017 A.1.2, RFC 5915 Section 3, RFC 5958 Section 2),
a version this document does not define, undefined components, and an
RSASSA-PSS hash or mask generation function outside the sets this version
of RFC 8017 lists (A.2.1, A.2.3: "SHALL be"). -/
def generatorMayTrigger : Error → Prop
  | .unsupportedAlgorithm => True
  | .unsupportedCurve => True
  | .unsupportedPointFormat => True
  | .tlv => True
  | .asn1 => True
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

/-- ECPrivateKey on its own (RFC 5915 Sections 3 and 4) with its curve:
`none` when the key names a curve outside the scope (accepted without
interpreting the key, see the header). -/
structure EcKeyValue where
  key : EcPrivateKey
  curve : Option Curve

def ecPrivateKey (km : KeyMath) : Format EcKeyValue where
  denotes r b v := ∃ t, Encodes r t b ∧ EcPrivateKeyTlv r t v.key ∧
    ecKeyCurve .standalone v.key = v.curve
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
DER-encoded PrivateKeyInfo." The DER covers the PrivateKeyInfo encoding, not
the octets inside its privateKey and publicKey strings (RFC 5208 Section 5:
the RSA contents "are a BER encoding"). -/
def Pkcs8MediaType (km : KeyMath) (v : OneAsymmetricKey) (b : Bytes) : Prop :=
  (oneAsymmetricKey km).Generated .der v b

/-- RFC 8017 Appendix C: "When id-sha1, id-sha224, id-sha256, id-sha384,
id-sha512, id-sha512-224, and id-sha512-256 are used in an
AlgorithmIdentifier, the parameters (which are optional) SHOULD be omitted"
(B.1: "should generally be omitted"). -/
def HashParamsRecommended (h : AlgId) : Prop := digestOf h ≠ none → h.parameters = none

/-- The SHOULD and RECOMMENDED rules for RSASSA-PSS-params written under DER:
hashAlgorithm and the HashAlgorithm inside the id-mgf1 parameters without
parameters (RFC 8017 Appendix C and B.1, as `HashParamsRecommended`); and
RFC 8017 A.2.3: "For MGF1 ... it is RECOMMENDED that the underlying hash
function be the same as the one identified by hashAlgorithm". Under DER a
component equal to its DEFAULT is not written (X.690 11.5), so the defaults
`sha1` and `mgf1SHA1` (whose hash carries NULL parameters, A.2.1) never
appear in the output and are exempt from the parameters rule. -/
def PssRecommended (p : PssParams) : Prop :=
  (p.hashAlgorithm = sha1Default ∨ HashParamsRecommended p.hashAlgorithm) ∧
  (p.maskGenAlgorithm = mgf1Sha1Default ∨
    ∀ h, Mgf1HashOf p.maskGenAlgorithm h → HashParamsRecommended h) ∧
  (p.maskGenAlgorithm.algorithm = oidMgf1 →
    ∀ h, Mgf1HashOf p.maskGenAlgorithm h → h.algorithm = p.hashAlgorithm.algorithm)

/-- The SHOULD rules for a generator of OneAsymmetricKey: DER (RFC 5958
Section 2); version v1 when publicKey is absent (Section 2, "version is set
to v1"; Appendix A, "else the version should be v1"); for an EC key (any
named curve), the ECPrivateKey publicKey field (RFC 5915 Section 3, "SHOULD
always include") and DER for the inner ECPrivateKey (RFC 5915 Section 4,
"generators SHOULD use Distinguished Encoding Rules (DER)"); and for an
id-RSASSA-PSS key, `PssRecommended` on its parameters. -/
def OakRecommended (r : Rules) (v : OneAsymmetricKey) : Prop :=
  r = .der ∧ (v.raw.publicKey = none → v.raw.version = 0) ∧
  ((∃ x, classify v.raw.privateKeyAlgorithm.algorithm = .ec x) →
    ∃ t key, Encodes .der t v.raw.privateKey ∧ EcPrivateKeyTlv .der t key ∧
      key.publicKey ≠ none) ∧
  ∀ params key pub, v.material = .rsaPss (some params) key pub → PssRecommended params

/-- RFC 5915 Sections 3 and 4 for a stand-alone ECPrivateKey. -/
def EcRecommended (r : Rules) (v : EcKeyValue) : Prop :=
  r = .der ∧ v.key.publicKey ≠ none

/-- RFC 5958 Sections 2 and 3: generators SHOULD use DER. -/
def PackageRecommended (r : Rules) : Prop := r = .der

def EncryptedRecommended (r : Rules) : Prop := r = .der

/-! ### Receivers -/

/-- RFC 5958 Section 2: "receivers MUST support BER [X.690], which also
includes DER". A conforming receiver of OneAsymmetricKey / PrivateKeyInfo is
a BER decoder. -/
def OakReceiver (km : KeyMath) (dec : Bytes → Except Error OneAsymmetricKey) : Prop :=
  (oneAsymmetricKey km).Decoder .ber dec

/-- RFC 5958 Section 2, the same rule for AsymmetricKeyPackage. -/
def PackageReceiver (km : KeyMath) (dec : Bytes → Except Error (List OneAsymmetricKey)) : Prop :=
  (asymmetricKeyPackage km).Decoder .ber dec

/-- RFC 5958 Section 3 step 1: "receivers MUST support BER [X.690], which also
includes DER"; the outer EncryptedPrivateKeyInfo is read under the same
rule. -/
def EpkiReceiver (dec : Bytes → Except Error EncryptedPrivateKeyInfo) : Prop :=
  encryptedPrivateKeyInfo.Decoder .ber dec

/-- RFC 5915 Section 4: receivers "SHOULD be prepared to handle Basic Encoding
Rules (BER) [X.690] and DER". BER handling is a SHOULD, so a stand-alone
ECPrivateKey decoder conforms under either rule set. -/
def EcKeyReceiver (km : KeyMath) (dec : Bytes → Except Error EcKeyValue) : Prop :=
  ∃ r, (ecPrivateKey km).Decoder r dec

end Keys
