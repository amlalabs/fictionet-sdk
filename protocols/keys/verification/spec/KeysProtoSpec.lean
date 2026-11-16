import Charsets.Iso2022
import Charsets.Repertoire
/-
# Private key formats: the specification

## MUST table

Names below are in `Keys`. SHALL rules in the ASN.1 modules are included.
Generator validity uses `Format.Generated`; optional mathematical checks
remain optional for receivers. This table does not turn a SHOULD into a
MUST or extend the declared algorithm profile.

| RFC section | Mandatory rule | Definition |
| --- | --- | --- |
| 5208 section 5; 5958 section 2, Appendix A | PrivateKeyInfo / OneAsymmetricKey fields, implicit attributes and public key, and version/public-key correlation. | `OakTlv`, `OakMust`, `oneAsymmetricKey` |
| 5958 section 2 | A package is a nonempty sequence of conforming keys. | `PackageTlv`, `asymmetricKeyPackage` |
| 5958 section 2 | Receivers support BER, including DER, for keys and packages. | `OakReceiver`, `PackageReceiver`, `BerTlv`, `BerSeq` |
| 5208 section 5 | RSA privateKey contains a BER RSAPrivateKey. | `OakMust`, `LayerMust`, `RsaPrivateKeyTlv` |
| 5208 section 6; 5958 section 3 | EncryptedPrivateKeyInfo contains the encryption identifier and encrypted plaintext key encoding. | `EpkiTlv`, `EncryptedHolds`, `EncryptedGenerated` |
| 5958 section 3 | Support BER for the decrypted PrivateKeyInfo. | `EncryptedHolds`, `OakReceiver` |
| 5958 section 7.1 | An application/pkcs8 object is DER encoded. | `Pkcs8MediaType` |
| 5915 section 3 | ECPrivateKey version is one, privateKey has the order-derived length, and parameters are namedCurve. | `EcPrivateKeyTlv`, `EcKeyMust`, `Curve.privateKeyLength` |
| 5915 section 3 | Generators always include parameters, including when the outer algorithm already gives the curve. | `EcKeyMust`, `EcKeyMay`, `generatorMayTrigger`, `Format.Generated` |
| 5915 section 3; 5480 section 2.2 | EC publicKey is an encoded matching public point; invalid first octets are rejected, and hybrid form is not used. | `EcPublicMust`, `EcPublicMay`, `EcPointPrefixOk`, `EcPointLengthOk`, `Format.Generated` |
| 5480 sections 2.1.1, 2.1.2 | EC algorithm parameters are present and identify a named curve; implicitCurve and specifiedCurve are prohibited. | `AlgMust`, `NamedCurveParams` |
| 5480 section 2.2 | Uncompressed points are supported; compressed points may be refused. | `EcPointPrefixOk`, `EcPublicMay`, `Format.Decoder` |
| 8017 section 3, Appendix A.1 | Generated RSA keys obey the modulus, exponent, prime, private exponent and CRT relations. | `RsaPublicMath`, `RsaPrivateKey.MathValid`, `RsaKeyMay`, `Format.Generated` |
| 8017 Appendix A.1, Appendix C | rsaEncryption parameters are present NULL. | `AlgMust` |
| 8017 Appendix A.1.1 | RSAPublicKey contains the modulus and public exponent. | `RsaPublicKeyTlv`, `RsaPubOfBits` |
| 8017 Appendix A.1.2 | Two-prime version is zero without otherPrimeInfos; multi-prime version is one with a nonempty otherPrimeInfos. | `RsaKeyMust`, `OtherPrimeTlv`, `RsaPrivateKeyTlv` |
| 8017 Appendix A.2.3, Appendix C | Private-key RSASSA-PSS parameters are present and follow the explicit-tagged ASN.1 syntax and defaults. | `AlgMust`, `PssParamsTlv`, `DefaultComp` |
| 8017 Appendix A.2.1, Appendix B.1 | MGF1 parameters identify the hash; listed hash identifiers accept both absent and NULL parameters. | `PssMust`, `Mgf1HashOf`, `HashParamsOk`, `HashSame` |
| 8017 Appendix A.2.3 | Salt length is nonnegative; trailerField is one; default components are omitted in DER. | `PssMust`, `DefaultComp`, `PssParamsTlv` |
| 4055 sections 1.2, 3.1 | A PSS-restricted key is used only for PSS. | `KeyMaterial.Permits` |
| 4055 section 3.3 | With key parameters present, signature parameters match except that signature salt length may be greater. | `PssParamsAllow`, `KeyMaterial.Permits` |
| 8410 section 3 | X25519, X448, Ed25519 and Ed448 algorithm parameters are absent. | `AlgMust`, `CurveAlg` |
| 8410 section 7 | CurvePrivateKey is an inner OCTET STRING with the algorithm's private-key length; optional publicKey has the public-key length. | `OakMust`, `CurveKeyMust`, `CurvePublicMust` |
| 7748 sections 5, 6; 8032 sections 5.1.5, 5.2.5, via 8410 section 7 | Generated curve key pairs match their specified scalar pruning, base point and public-key encoding. | `keyPairMatches`, `x25519Public`, `x448Public`, `ed25519Public`, `ed448Public`, `OakGeneratorRules`, `Format.Generated` |
| 5958 Appendix A; X.690 clauses 8, 10, 11 | ASN.1 tags, lengths, primitive contents, constructed strings, SET ordering and DEFAULT omission obey the selected BER/DER rules. | `Encodes`, `Tlv.wf`, `Tlv.intrinsic`, `UniversalNode`, `OctetStr`, `BitStr`, `SetOfOrder`, `DefaultComp` |
| X.690 clauses 8.23, 11.4, via 5958 Appendix A | Registered character strings obey repertoire, designation and invocation rules; supplied register extends the held sound entries. | `CharacterContent`, `RegisterString`, `OakReceiver`, `PackageReceiver`, `Charsets.Iso2022.Register.Sound` |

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
* RFC 4055 Sections 1.2, 3.1 and 3.3: what an id-RSASSA-PSS key means
  and how key parameters constrain signatures. The absent-parameters
  exception in RFC 4055 Section 3.1 and RFC 5756 Section 2 applies to
  SubjectPublicKeyInfo, not privateKeyAlgorithm.
* Referenced by those for the parts they delegate: RFC 5480 Sections 2.1.1,
  2.1.1.1, 2.1.2 and 2.2 (EC algorithm identifiers, named curves, ECPoint),
  RFC 5911 (the `Attribute` type RFC 5958 imports), ITU-T X.680 and X.690
  (2002 editions cited by RFC 5958 and RFC 5915; ASN.1, BER and DER),
  ISO 6093 (1985, decimal REAL syntax),
  RFC 7748 Sections 5 and 6 and RFC 8032 Sections 5.1.5 and 5.2.5 (key
  lengths and public-key derivation for the four curve25519/curve448
  algorithms), SEC 1 Sections 2 and 3 (EC arithmetic and encodings), SEC 2
  Sections 2.4.2, 2.5.1 and 2.6.1 (curve constants), and RFC 6234 Sections
  4.2, 5.2, 6.3 and 6.4 (SHA-512 for Ed25519 seed expansion).
* ECMA-35 Section 13.1 (the ISO 2022 escape-sequence syntax referenced by
  X.690 character-string rules).

## Scope

The formats a Fictionet TLS or SSH stack reads and writes for its keys:

1. OneAsymmetricKey / PrivateKeyInfo, version v1 and v2, for these
   algorithms: rsaEncryption; id-RSASSA-PSS (RFC 8017 A.2.3 and Appendix C,
   with its RSASSA-PSS-params present; TLS 1.3 signs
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
AsymmetricKeyPackage conforms only as a BER decoder (`OakReceiver`,
`PackageReceiver`). Section 3 requires BER support for the decrypted
PrivateKeyInfo; it does not specify an outer EncryptedPrivateKeyInfo
receiver rule (`EpkiReceiver`). RFC 5958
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

Public-key derivation and EC point membership are specified concretely
from SEC 1, RFC 7748 and RFC 8032. A receiver need not perform these
checks, but a generator must produce valid, matching keys. `KeyMath`
permits an equivalent presentation only with equivalence proofs.

## Where the sources disagree

RSASSA-PSS contexts and the salt-length default require care.

* RFC 8017 Appendix C requires present RSASSA-PSS-params. The exception
  for subject public key information in RFC 4055 Section 3.1 does not
  apply to privateKeyAlgorithm. An absent parameter can still have a
  syntactic reading, but breaks `AlgMust` and cannot be accepted or
  generated under this private-key format contract.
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
  to sha512-256WithRSAEncryption). Reason: these are outside the declared
  TLS and SSH key profile. In particular id-RSAES-OAEP can identify keys
  in other profiles (RFC 4055 Section 4); this is not a claim that the OID
  is invalid for keys. They are `.unknown` here (opaque or rejected).
* Version numbers other than v1 and v2. Reason: the RFCs define no
  components for them, and Version is extensible (`(v1, ..., v2)` in
  RFC 5958 Appendix A, `(v1,...)` in RFC 5208 Appendix A), so the RFCs do
  not require a receiver to reject them; a decoder may (`OakMay`).
* Decryption of EncryptedPrivateKeyInfo. Reason: the key-encryption
  algorithms (PBES2 and others) are defined in RFC 8018 and RFC 7292, not in
  these RFCs; RFC 5208 and 5958 leave KeyEncryptionAlgorithms as an open set.
  The spec takes a decryption function as a parameter (`Decryption`) and
  states what the plaintext must be.
* The type-specific contents of attribute values, and of the parameters of
  algorithms outside the scope. Reason: RFC 5958 leaves
  OneAsymmetricKeyAttributes and PrivateKeyAlgorithms as open sets "for local
  profiles" and defines no attribute type; such values are kept as
  transmitted TLV trees. Universal-tag intrinsic encoding rules still
  apply; additional constraints imposed by a local attribute or algorithm
  declaration require that external profile.
* The CMS ContentInfo wrapper around AsymmetricKeyPackage and the CMS
  protecting content types (RFC 5958 Section 4). Reason: defined in RFC 5652
  and RFC 5083; a key file does not carry them.
* PEM text (RFC 5958 Section 5, RFC 5915 Section 4). Reason: a textual
  wrapper defined by RFC 7468 and RFC 4648, not a DER format.
* PKCS #12 and .pvk (RFC 5958 Section 5). Reason: other formats, named only
  as alternatives.
* X.509 SubjectPublicKeyInfo, certificate keyUsage, certificate signatures
  and user-interface algorithm names (RFC 8410 Sections 4 to 6 and 8).
  Reason: this package specifies private-key messages and their contained
  public keys, not certificates, signing operations or a display interface.

## Character strings defined by the International Register

TeletexString, VideotexString, GraphicString, GeneralString and
ObjectDescriptor contents are read as `Charsets.Iso2022` states: the
ISO 2022 code structure with the assumed designations of X.690 (2002)
Table 3 (8.21.5), and under DER the one coding 11.4 leaves, with no
designation of an entry already designated and every designation into the
lowest numbered G or C set (`RegisterString`, `CharacterContent`).

TeletexString is read with the register entries that module holds, which
are all the entries that define the type. The other types are defined by
entries it does not hold: VideotexString by 13, 72, 73, 89, 108, 128 and
129 besides the ones held, GraphicString by every G set, GeneralString by
every G and every C set (X.680 (2002) Table 6). For them the register is a
parameter `reg` of every definition that reads an open value. A receiver's
register agrees with the entries held (`Charsets.Iso2022.Register.Extends`)
and is sound (`Charsets.Iso2022.Register.Sound`); see `OakReceiver`.
-/
import KeysProtoSpec.Arithmetic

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

/-- X.690 8.19 and 8.20: nonempty, minimally encoded base-128 arcs. -/
def RelativeOidContent (b : Bytes) : Prop :=
  ∃ arcs : List Nat, arcs ≠ [] ∧ b = arcs.flatMap (fun n => continued (base128 n))

/-- X.690 8.21.4: NumericString and PrintableString alphabets. -/
def AsciiDigit (x : UInt8) : Prop := 48 ≤ x.toNat ∧ x.toNat ≤ 57

def PrintableOctet (x : UInt8) : Prop :=
  AsciiDigit x ∨ (65 ≤ x.toNat ∧ x.toNat ≤ 90) ∨
  (97 ≤ x.toNat ∧ x.toNat ≤ 122) ∨ x.toNat ∈ [32,39,40,41,43,44,45,46,47,58,61,63]

/-- UTF8String: Unicode scalar values have no surrogate code points.
UTF-8 uses the shortest encoding of each scalar.
Every scalar value is accepted, whichever version of Unicode assigned it
(RFC 3629 section 3: U+0000 to U+10FFFF without the surrogates). -/
def UnicodeScalar (n : Nat) : Prop := n ≤ 0x10ffff ∧ ¬ (0xd800 ≤ n ∧ n ≤ 0xdfff)

def Utf8Scalar (n : Nat) : Bytes :=
  if n < 128 then [n.toUInt8]
  else if n < 2048 then [(192 + n / 64).toUInt8, (128 + n % 64).toUInt8]
  else if n < 65536 then [(224 + n / 4096).toUInt8, (128 + n / 64 % 64).toUInt8,
    (128 + n % 64).toUInt8]
  else [(240 + n / 262144).toUInt8, (128 + n / 4096 % 64).toUInt8,
    (128 + n / 64 % 64).toUInt8, (128 + n % 64).toUInt8]

/-- ISO 2022 escape syntax (ECMA-35 Section 13.1): ESC, zero or more
intermediate characters from columns two, then a final character from
columns three to seven. X.690 (2002) Table 3 and 8.21.10 prohibit explicit
escape sequences in IA5String and UTF8String. -/
def NoEscapeSequences (characters : List Nat) : Prop :=
  ¬ ∃ initial intermediates final rest,
    characters = initial ++ [27] ++ intermediates ++ [final] ++ rest ∧
    (∀ x ∈ intermediates, 32 ≤ x ∧ x ≤ 47) ∧ 48 ≤ final ∧ final ≤ 126

/-- X.690 (2002) 8.21.9: Unicode transfer encodings cannot switch character
sets. The shift controls and designation forms are ISO 2022 (ECMA-35
Sections 7.3, 13 and 14). Other ISO 6429 controls remain possible. -/
def NoCharsetSwitches (characters : List Nat) : Prop :=
  (∀ x ∈ characters, x ≠ 14 ∧ x ≠ 15 ∧ x ≠ 142 ∧ x ≠ 143) ∧
  ¬ ∃ initial intermediates final rest,
    characters = initial ++ [27] ++ intermediates ++ [final] ++ rest ∧
    (((∃ first tail, intermediates = first :: tail ∧ first ≠ 35 ∧ first ≠ 39 ∧ first ≠ 44) ∧
      (∀ x ∈ intermediates, 32 ≤ x ∧ x ≤ 47) ∧
      48 ≤ final ∧ final ≤ 126) ∨
     (intermediates = [] ∧ (final = 78 ∨ final = 79 ∨ final = 110 ∨ final = 111 ∨
       final = 124 ∨ final = 125 ∨ final = 126)))

/-- X.690 (2002) 8.21.10: shortest UTF-8 sequences, without escapes. -/
def Utf8Content (b : Bytes) : Prop :=
  ∃ chars : List Nat, (∀ n ∈ chars, UnicodeScalar n) ∧
    NoEscapeSequences chars ∧ b = chars.flatMap Utf8Scalar

/-- Decimal lexical components, ISO 6093 Sections 6 to 8. -/
def DecimalDigits (b : Bytes) : Prop := b ≠ [] ∧ ∀ x ∈ b, AsciiDigit x

def DecimalNonzero (b : Bytes) : Prop := ∃ x ∈ b, x ≠ 48

def DecimalSign (b : Bytes) : Prop := b = [] ∨ b = [43] ∨ b = [45]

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
  first.toNat ≥ 128 ∧ first.toNat / 16 % 4 < 3 ∧ beValue mantissa > 0 ∧
  ((first.toNat % 4 < 3 ∧ exponent.length = first.toNat % 4 + 1 ∧
      tail = exponent ++ mantissa) ∨
   (first.toNat % 4 = 3 ∧ ∃ (size : UInt8),
      size.toNat ≥ 1 ∧ exponent.length = size.toNat ∧
      tail = size :: (exponent ++ mantissa) ∧ IntMinimal exponent))

/-- X.690 (2002) 8.5 and 11.3: zero, infinities, binary and decimal REAL.
The other special-value octets are reserved in this edition. -/
def RealContent (r : Rules) (b : Bytes) : Prop :=
  b = [] ∨ b = [64] ∨ b = [65] ∨
  (∃ first tail exponent mantissa, b = first :: tail ∧
    BinaryRealParts first tail exponent mantissa ∧
    (r = .der → first.toNat / 4 % 16 = 0 ∧ IntMinimal exponent ∧
      (first.toNat % 4 = 3 → exponent.length ≥ 4) ∧
      ∃ head rest, mantissa = head :: rest ∧ head ≠ 0 ∧ beValue mantissa % 2 = 1)) ∨
  (∃ first tail, b = first :: tail ∧ DecimalReal first.toNat tail ∧
    (r = .der → first = 3 ∧ DecimalRealDer tail))

/-- Decimal values for the useful time types, X.680 Sections 42 and 43. -/
def decimalValue (b : Bytes) : Nat :=
  b.foldl (fun n x => 10 * n + (x.toNat - 48)) 0

def TimeDigits (size : Nat) (b : Bytes) : Prop :=
  b.length = size ∧ ∀ x ∈ b, AsciiDigit x

def CalendarDate (year month day : Nat) : Prop :=
  1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧
  day ≤ (if month = 2 then
    if year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0) then 29 else 28
    else if month ∈ [4, 6, 9, 11] then 30 else 31)

/-- Signed UTC offsets. GeneralizedTime additionally permits integral-hour
offsets without the minute component. -/
def TimeOffset (wholeHours : Bool) (b : Bytes) : Prop :=
  ∃ sign hours minutes, (sign = 43 ∨ sign = 45) ∧ b = sign :: (hours ++ minutes) ∧
    TimeDigits 2 hours ∧ decimalValue hours ≤ 23 ∧
    ((TimeDigits 2 minutes ∧ decimalValue minutes ≤ 59) ∨
      (wholeHours = true ∧ minutes = []))

/-- X.680 43.3 and X.690 11.8. The two-digit year leaves the century open;
using the year in 2000 to 2099 here tests whether its date is possible in
some century, without assigning a century to the encoded value. -/
def UtcTimeContent (r : Rules) (b : Bytes) : Prop :=
  ∃ year month day hours minutes seconds zone,
    b = year ++ month ++ day ++ hours ++ minutes ++ seconds ++ zone ∧
    TimeDigits 2 year ∧ TimeDigits 2 month ∧ TimeDigits 2 day ∧
    CalendarDate (2000 + decimalValue year) (decimalValue month) (decimalValue day) ∧
    TimeDigits 2 hours ∧ decimalValue hours ≤ 23 ∧
    TimeDigits 2 minutes ∧ decimalValue minutes ≤ 59 ∧
    (seconds = [] ∨ (TimeDigits 2 seconds ∧ decimalValue seconds ≤ 59)) ∧
    (zone = [90] ∨ TimeOffset false zone) ∧
    (r = .der → seconds ≠ [] ∧ zone = [90])

/-- X.680 42.3 and X.690 11.7: calendar date, a time with hour, minute or
second precision, optional decimal fraction, and optional UTC designator
or offset. DER requires seconds, UTC and a minimal fractional second. -/
def GeneralizedTimeContent (r : Rules) (b : Bytes) : Prop :=
  ∃ year month day hours minutes seconds fraction zone,
    b = year ++ month ++ day ++ hours ++ minutes ++ seconds ++ fraction ++ zone ∧
    TimeDigits 4 year ∧ TimeDigits 2 month ∧ TimeDigits 2 day ∧
    CalendarDate (decimalValue year) (decimalValue month) (decimalValue day) ∧
    TimeDigits 2 hours ∧ decimalValue hours ≤ 23 ∧
    (minutes = [] ∨ (TimeDigits 2 minutes ∧ decimalValue minutes ≤ 59)) ∧
    (seconds = [] ∨ (minutes ≠ [] ∧ TimeDigits 2 seconds ∧ decimalValue seconds ≤ 60)) ∧
    (fraction = [] ∨ ∃ mark digits, (mark = 44 ∨ mark = 46) ∧
      fraction = mark :: digits ∧ DecimalDigits digits) ∧
    (zone = [] ∨ zone = [90] ∨ TimeOffset true zone) ∧
    (r = .der → seconds ≠ [] ∧ zone = [90] ∧
      (fraction = [] ∨ ∃ digits last initial,
        fraction = 46 :: digits ∧ digits = initial ++ [last] ∧ last ≠ 48))

/-- Contents of a character string type that the International Register
defines, of type `T`, read with the register `reg`.
* BER, X.690 (2002) 8.21.5: "the octets specified in ISO/IEC 2022 for
  encodings in an 8-bit environment, using the escape sequence and character
  codings registered in accordance with ISO 2375"; 8.21.5.1: only escape
  sequences that the entries defining the type specify; 8.21.5.2 and Table
  3: the assumed G0, C0 and C1; 8.21.5.3: "any escape sequence allowed by
  8.21.5.1 can appear at any time".
* DER, X.690 (2002) 11.4: escape sequences "only when the register entry
  for the character is not currently designated as the G0, G1, G2, G3, C0,
  or C1 set", and "All designations and invocations shall be into the
  smallest numbered G or C set for which there is an escape sequence
  defined in the entry". With 7.4 that leaves one coding
  (`Charsets.Iso2022.derCoding`). -/
def RegisterString (r : Rules) (reg : Charsets.Iso2022.Register)
    (T : Charsets.Iso2022.StringType) (b : Bytes) : Prop :=
  match r with
  | .ber => Charsets.Iso2022.IsBer reg T (b.map UInt8.toNat)
  | .der => Charsets.Iso2022.IsDer reg T (b.map UInt8.toNat)

instance (r : Rules) (reg : Charsets.Iso2022.Register) (T : Charsets.Iso2022.StringType)
    (b : Bytes) : Decidable (RegisterString r reg T b) := by
  unfold RegisterString
  cases r <;> infer_instance

/-- X.690 (2002) 8.21: intrinsic contents rules of the character string
types. The types of X.680 (2002) Table 6 that the International Register
defines are read as `RegisterString` says:
* 20, TeletexString: with the entries `Charsets.Iso2022.held` has, which are
  all the entries that define it;
* 21, VideotexString; 25, GraphicString; 27, GeneralString; 7,
  ObjectDescriptor, which is "[UNIVERSAL 7] IMPLICIT GraphicString"
  (X.680 (2002) 44.3): with the register `reg`, since entries that
  `Charsets.Iso2022.held` does not have define them.

UniversalString and BMPString use the allocated and private use positions
of ISO/IEC 10646-1:2000, the edition X.680 (2002) 2.2 cites (37.6, 37.7,
37.15; X.690 8.21.7 and 8.21.8). Its private use groups above 10FFFF are
valid UCS-4 positions; the UTF8String scalar limit does not apply to them. -/
def CharacterContent (r : Rules) (reg : Charsets.Iso2022.Register) (tag : Nat) (b : Bytes) :
    Prop :=
  match tag with
  | 7 | 25 => RegisterString r reg Charsets.Iso2022.graphic b
  | 20 => RegisterString r Charsets.Iso2022.held Charsets.Iso2022.teletex b
  | 21 => RegisterString r reg Charsets.Iso2022.videotex b
  | 27 => RegisterString r reg Charsets.Iso2022.general b
  | 12 => Utf8Content b
  | 18 => ∀ x ∈ b, x = 32 ∨ AsciiDigit x
  | 19 => ∀ x ∈ b, PrintableOctet x
  | 22 => (∀ x ∈ b, x.toNat < 128) ∧ NoEscapeSequences (b.map UInt8.toNat)
  | 26 => ∀ x ∈ b, 32 ≤ x.toNat ∧ x.toNat ≤ 126
  | 28 => ∃ chars : List Nat, (∀ n ∈ chars, Charsets.IsUcs2000 n) ∧ NoCharsetSwitches chars ∧
      b = chars.flatMap (fun n => [((n / 16777216) % 256).toUInt8,
        ((n / 65536) % 256).toUInt8, ((n / 256) % 256).toUInt8, (n % 256).toUInt8])
  | 30 => ∃ chars : List Nat, (∀ n ∈ chars, Charsets.IsBmp2000 n) ∧ NoCharsetSwitches chars ∧
      b = chars.flatMap (fun n => [(n / 256).toUInt8, (n % 256).toUInt8])
  | _ => True

/-- X.690 8.18 and Table 2: EXTERNAL requires a syntax reference, an
optional object descriptor, and exactly one encoding alternative. -/
def ExternalNode (r : Rules) (t : Tlv) : Prop :=
  ∃ direct indirect descriptor encoding,
    t = .cons .universal 8 (direct ++ indirect ++ descriptor ++ [encoding]) ∧
    (direct = [] ∨ ∃ x o, direct = [x] ∧ OidTlv x o) ∧
    (indirect = [] ∨ ∃ x i, indirect = [x] ∧ UInt x i) ∧
    (direct ≠ [] ∨ indirect ≠ []) ∧
    (descriptor = [] ∨ ∃ x b, descriptor = [x] ∧ OctetStr r .universal 7 x b) ∧
    ((∃ x, encoding = .cons .contextSpecific 0 [x]) ∨
      (∃ b, OctetStr r .contextSpecific 1 encoding b) ∨
      (∃ bits, BitStr r .contextSpecific 2 encoding bits))

/-- X.680 33.5 and 40.5: an automatically tagged identification CHOICE
in EMBEDDED PDV or CHARACTER STRING. X.690 8.17 and 8.22 use that type. -/
def IdentificationNode (t : Tlv) : Prop :=
  (∃ (a b : Tlv) (o p : Oid), t = .cons .contextSpecific 0 [a, b] ∧
    o.valid ∧ a = .prim .contextSpecific 0 o.content ∧
    p.valid ∧ b = .prim .contextSpecific 1 p.content) ∨
  (∃ o : Oid, o.valid ∧ t = .prim .contextSpecific 1 o.content) ∨
  (∃ i, IntTlv .contextSpecific 2 t i) ∨
  (∃ (a b : Tlv) (i : Int) (o : Oid), t = .cons .contextSpecific 3 [a, b] ∧
    IntTlv .contextSpecific 0 a i ∧ o.valid ∧ b = .prim .contextSpecific 1 o.content) ∨
  (∃ o : Oid, o.valid ∧ t = .prim .contextSpecific 4 o.content) ∨
  t = .prim .contextSpecific 5 []

/-- X.680 33.5 and 40.5 forbid data-value-descriptor in these two types;
automatic tagging gives the required data value tag two. -/
def EmbeddedNode (r : Rules) (t : Tlv) : Prop :=
  ∃ identification value b,
    t = .cons .universal t.num [.cons .contextSpecific 0 [identification], value] ∧
    IdentificationNode identification ∧ OctetStr r .contextSpecific 2 value b

/-- X.690 10.3 and 11.6: without the local type declaration universal
seventeen can be either SET (ordered by distinct tags) or SET OF (ordered
by complete encodings). These are the two possible DER orders. -/
def UntypedSetOrder (r : Rules) (children : List Tlv) : Prop :=
  SetOfOrder r children ∨
    (r = .der → children.Pairwise (fun a b =>
      a.cls.bits < b.cls.bits ∨ (a.cls = b.cls ∧ a.num < b.num)))

/-- X.690 clauses 8 and 10 to 11: an open type does not discard the
intrinsic rules of a universal tag. Profile-specific component constraints
still require the attribute or algorithm's own ASN.1 declaration. -/
def UniversalNode (r : Rules) (reg : Charsets.Iso2022.Register) (t : Tlv) : Prop :=
  if t.cls ≠ .universal then True else
  match t.num with
  | 0 | 14 | 15 => False
  | 1 => ∃ x, t = .prim .universal 1 [x] ∧ (r = .der → x = 0 ∨ x = 255)
  | 2 | 10 => ∃ b, t = .prim .universal t.num b ∧ IntMinimal b
  | 3 => ∃ bits, BitStr r .universal 3 t bits
  | 4 => ∃ b, OctetStr r .universal 4 t b
  | 5 => NullTlv t
  | 6 => ∃ o, OidTlv t o
  | 13 => ∃ b, t = .prim .universal 13 b ∧ RelativeOidContent b
  | 8 => ExternalNode r t
  | 11 | 29 => EmbeddedNode r t
  | 16 => ∃ children, t = .cons .universal 16 children
  | 17 => ∃ children, t = .cons .universal 17 children ∧ UntypedSetOrder r children
  | 9 => ∃ b, t = .prim .universal 9 b ∧ RealContent r b
  | 23 => ∃ b, OctetStr r .universal 23 t b ∧ UtcTimeContent r b
  | 24 => ∃ b, OctetStr r .universal 24 t b ∧ GeneralizedTimeContent r b
  | 7 | 12 | 18 | 19 | 20 | 21 | 22 | 25 | 26 | 27 | 28 | 30 =>
      ∃ b, OctetStr r .universal t.num t b ∧ CharacterContent r reg t.num b
  -- X.680 (2002) Table 1 reserves all remaining universal tags.
  | _ => False

mutual
/-- X.690 8.1.4: the same intrinsic rules apply recursively inside open
constructed values, including unknown algorithm parameters and attributes. -/
def Tlv.intrinsic (r : Rules) (reg : Charsets.Iso2022.Register) (t : Tlv) : Prop :=
  UniversalNode r reg t ∧ match t with
    | .prim _ _ _ => True
    | .cons _ _ children => Tlv.intrinsicList r reg children

def Tlv.intrinsicList (r : Rules) (reg : Charsets.Iso2022.Register) : List Tlv → Prop
  | [] => True
  | t :: ts => t.intrinsic r reg ∧ Tlv.intrinsicList r reg ts
end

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

def AttributeTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Tlv) (a : Attribute) : Prop :=
  ∃ ot, t = .cons .universal 16 [ot, .cons .universal 17 a.values] ∧
    OidTlv ot a.attrType ∧ SetOfOrder r a.values ∧ Tlv.intrinsicList r reg a.values

/-- RFC 5958 Section 2: `attributes [0] Attributes OPTIONAL` with
`Attributes ::= SET OF Attribute`, implicitly tagged. -/
def AttributesTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Tlv)
    (as : List Attribute) : Prop :=
  ∃ ts, t = .cons .contextSpecific 0 ts ∧ List.Forall₂ (AttributeTlv r reg) ts as ∧ SetOfOrder r ts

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

def OakTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Tlv) (k : RawOak) : Prop :=
  ∃ vt at_ pt rest, t = .cons .universal 16 (vt :: at_ :: pt :: rest) ∧
    UInt vt k.version ∧ AlgIdTlv at_ k.privateKeyAlgorithm ∧ at_.intrinsic r reg ∧
    OctetStr r .universal 4 pt k.privateKey ∧
    ∃ attrPart pubPart, rest = attrPart ++ pubPart ++ k.extensions ∧
      (match k.attributes with
        | none => attrPart = []
        | some as => ∃ x, attrPart = [x] ∧ AttributesTlv r reg x as) ∧
      (match k.publicKey with
        | none => pubPart = []
        | some bits => ∃ x, pubPart = [x] ∧ BitStr r .contextSpecific 1 x bits) ∧
      (∀ x ∈ k.extensions, ¬ x.HasTag .contextSpecific 0 ∧ ¬ x.HasTag .contextSpecific 1 ∧ x.intrinsic r reg)

/-- RFC 5958 Section 2: `AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF
OneAsymmetricKey`. The size bound is the rule `.emptyPackage`. -/
def PackageTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Tlv)
    (ks : List RawOak) : Prop :=
  ∃ ts, t = .cons .universal 16 ts ∧ List.Forall₂ (OakTlv r reg) ts ks

/-- EncryptedPrivateKeyInfo (RFC 5208 Section 6, RFC 5958 Section 3):
`SEQUENCE { encryptionAlgorithm AlgorithmIdentifier, encryptedData OCTET
STRING }`. -/
structure EncryptedPrivateKeyInfo where
  encryptionAlgorithm : AlgId
  encryptedData : Bytes

def EpkiTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Tlv)
    (v : EncryptedPrivateKeyInfo) : Prop :=
  ∃ at_ dt, t = .cons .universal 16 [at_, dt] ∧ AlgIdTlv at_ v.encryptionAlgorithm ∧
    at_.intrinsic r reg ∧ OctetStr r .universal 4 dt v.encryptedData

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

/-- RFC 6234 Sections 3 and 6.4: rotation of a 64-bit word. -/
def rotr64 (x n : Nat) : Nat := (x / 2 ^ n + x * 2 ^ (64 - n)) % 2 ^ 64

/-- RFC 6234 Section 5.2: SHA-512 round constants in order. -/
def sha512Constants : List Nat := [
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- RFC 6234 Section 6.3: SHA-512 initial chaining value. -/
def sha512Initial : List Nat := [0x6a09e667f3bcc908, 0xbb67ae8584caa73b,
  0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
  0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- RFC 8032 Section 5.1.5: SHA-512 of the 32-octet Ed25519 seed.
RFC 6234 Sections 4.2 and 6.4 give padding and compression. Only this
fixed input length is needed; other lengths are not private keys. -/
def ed25519KeyHash (seed : Bytes) : Bytes :=
  if seed.length ≠ 32 then [] else
  let block := seed ++ [0x80] ++ List.replicate 93 0 ++ [1, 0]
  let initialWords := (List.range 16).map (fun i => beValue ((block.drop (8 * i)).take 8))
  let words := (List.range 64).foldl (fun ws i =>
    let t := i + 16
    let x := ws.getD (t - 2) 0
    let y := ws.getD (t - 15) 0
    ws ++ [((rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x / 2 ^ 6)) + ws.getD (t - 7) 0 +
      (rotr64 y 1 ^^^ rotr64 y 8 ^^^ (y / 2 ^ 7)) + ws.getD (t - 16) 0) % 2 ^ 64]) initialWords
  let final := (List.range 80).foldl (fun s i =>
    let a := s.getD 0 0; let b := s.getD 1 0; let c := s.getD 2 0; let d := s.getD 3 0
    let e := s.getD 4 0; let f := s.getD 5 0; let g := s.getD 6 0; let h := s.getD 7 0
    let t1 := h + (rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41) +
      ((e &&& f) ^^^ ((e ^^^ (2 ^ 64 - 1)) &&& g)) + sha512Constants.getD i 0 + words.getD i 0
    let t2 := (rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39) +
      ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    [(t1 + t2) % 2 ^ 64, a, b, c, (d + t1) % 2 ^ 64, e, f, g]) sha512Initial
  (List.range 8).flatMap (fun i =>
    let w := (final.getD i 0 + sha512Initial.getD i 0) % 2 ^ 64
    (List.range 8).reverse.map (fun j => (w / 2 ^ (8 * j) % 256).toUInt8))

/-- RFC 8032 Appendix B, sha3_transform: Keccak round constants. -/
def keccakConstants : List Nat := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- RFC 8032 Appendix B, sha3_transform: theta, rho, pi, chi and iota.
Lanes are indexed by x + 5*y, rotations are to the left. -/
def keccakRound (s : List Nat) (rc : Nat) : List Nat :=
  let rotations := [0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]
  let c := (List.range 5).map (fun x => (List.range 5).foldl (fun v y => v ^^^ s.getD (x + 5*y) 0) 0)
  let t := (List.range 25).map (fun i => s.getD i 0 ^^^ c.getD ((i+4)%5) 0 ^^^
    rotr64 (c.getD ((i+1)%5) 0) 63)
  let rotated := (List.range 25).map (fun i => rotr64 (t.getD i 0) (64 - rotations.getD i 0))
  let permuted := (List.range 25).foldl (fun b i =>
    b.set (i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)) (rotated.getD i 0)) (List.replicate 25 0)
  (List.range 25).map (fun i =>
    let row := 5 * (i / 5)
    let v := permuted.getD i 0 ^^^
      ((permuted.getD (row + (i+1)%5) 0 ^^^ (2^64-1)) &&& permuted.getD (row + (i+2)%5) 0)
    if i = 0 then v ^^^ rc else v)

/-- RFC 8032 Section 5.2.5 and Appendix B, shake256: 114 octets of
SHAKE256 for a 57-octet Ed448 seed. Both input and output fit one 136-octet
rate block, with domain byte 31 and the final padding bit. -/
def ed448KeyHash (seed : Bytes) : Bytes :=
  if seed.length ≠ 57 then [] else
  let block := seed ++ [31] ++ List.replicate 77 0 ++ [128]
  let initial := (List.range 25).map (fun i =>
    if i < 17 then beValue (((block.drop (8*i)).take 8).reverse) else 0)
  let final := keccakConstants.foldl keccakRound initial
  ((final.take 17).flatMap (fun w => (List.range 8).map (fun j => (w / 2^(8*j) % 256).toUInt8))).take 114

/-- The key families whose mathematical meaning is defined below. -/
inductive KeyKind
  | ec (c : Curve)
  | curve (a : CurveAlg)

/-- Modular exponentiation, by the ordinary binary expansion of the exponent. -/
def fieldPow (p x n : Nat) : Nat :=
  if h : n = 0 then 1 % p else
    let y := fieldPow p x (n / 2)
    let z := y * y % p
    if n % 2 = 0 then z else z * x % p
termination_by n
decreasing_by omega

/-- Subtraction and inversion in a prime field. The inverse formula is
Fermat's identity, also specified in RFC 7748 Section 5 and RFC 8032. -/
def fieldSub (p x y : Nat) : Nat := (x % p + p - y % p) % p

def fieldInv (p x : Nat) : Nat := fieldPow p x (p - 2)

/-- Fixed-width unsigned integers, SEC 1 Section 2.3.7 and RFC 7748 Section 5. -/
def natBytesBE (size n : Nat) : Bytes :=
  (List.range size).reverse.map (fun i => (n / 256 ^ i % 256).toUInt8)

def natBytesLE (size n : Nat) : Bytes := (natBytesBE size n).reverse

def littleEndianValue (b : Bytes) : Nat := beValue b.reverse

/-- Prime fields and curve coefficients from SEC 2 Sections 2.4.2, 2.5.1
and 2.6.1. All three short Weierstrass equations have coefficient a = -3. -/
def Curve.fieldPrime : Curve → Nat
  | .p256 => 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
  | .p384 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff
  | .p521 => 2 ^ 521 - 1

def Curve.coefficientB : Curve → Nat
  | .p256 => 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  | .p384 => 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
  | .p521 => 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00

/-- SEC 2 base points, represented by their affine coordinates. -/
def Curve.basePoint : Curve → Nat × Nat
  | .p256 =>
      (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
       0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)
  | .p384 =>
      (0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
       0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f)
  | .p521 =>
      (0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66,
       0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650)

/-- SEC 1 Section 2.2.1: the finite points on the curve. The three curves
have cofactor one, so these non-infinity points are in the base-point group. -/
def EcAffineValid (c : Curve) (q : Nat × Nat) : Prop :=
  let p := c.fieldPrime
  q.1 < p ∧ q.2 < p ∧
    q.2 ^ 2 % p = (q.1 ^ 3 + (p - 3) * q.1 + c.coefficientB) % p

/-- SEC 1 Section 2.2.1 group addition, with none denoting infinity. -/
def ecAdd (c : Curve) (left right : Option (Nat × Nat)) : Option (Nat × Nat) :=
  match left, right with
  | none, q => q
  | q, none => q
  | some (x, y), some (u, v) =>
      let p := c.fieldPrime
      if x = u ∧ (y + v) % p = 0 then none else
        let slope :=
          if x = u then ((3 * x * x + p - 3) * fieldInv p (2 * y)) % p
          else fieldSub p v y * fieldInv p (fieldSub p u x) % p
        let rx := fieldSub p (fieldSub p (slope * slope) x) u
        let ry := fieldSub p (slope * fieldSub p x rx) y
        some (rx, ry)

/-- Multiplication in the SEC 1 group, using the scalar's binary expansion. -/
def ecMul (c : Curve) (n : Nat) (q : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if h : n = 0 then none else
    let half := ecMul c (n / 2) q
    let twice := ecAdd c half half
    if n % 2 = 0 then twice else ecAdd c twice q
termination_by n
decreasing_by omega

/-- SEC 1 Section 2.3.3 and RFC 5480 Section 2.2: either permitted encoding
of an affine point. Coordinates must already be field elements. -/
def EcPointEncoding (c : Curve) (q : Nat × Nat) (b : Bytes) : Prop :=
  q.1 < c.fieldPrime ∧ q.2 < c.fieldPrime ∧
    (b = [4] ++ natBytesBE c.fieldBytes q.1 ++ natBytesBE c.fieldBytes q.2 ∨
     b = [(2 + q.2 % 2).toUInt8] ++ natBytesBE c.fieldBytes q.1)

def ecPointIsValid (c : Curve) (b : Bytes) : Prop :=
  ∃ q, EcAffineValid c q ∧ EcPointEncoding c q b

/-- The primes and scalar pruning of RFC 7748 Section 5. RFC 8032 uses
the same pruning on the first part of the hashed secret. -/
def prime25519 : Nat := 2 ^ 255 - 19

def prime448 : Nat := 2 ^ 448 - 2 ^ 224 - 1

def prune25519 (b : Bytes) : Nat :=
  2 ^ 254 + (littleEndianValue b % 2 ^ 254 / 8) * 8

def prune448 (b : Bytes) : Nat :=
  2 ^ 447 + (littleEndianValue b % 2 ^ 447 / 4) * 4

/-- Projective coordinates and the delayed swap in RFC 7748 Section 5. -/
structure MontgomeryState where
  x2 : Nat
  z2 : Nat
  x3 : Nat
  z3 : Nat
  swap : Bool

def montgomeryStep (p a24 u scalar : Nat) (s : MontgomeryState) (bit : Nat) : MontgomeryState :=
  let k := scalar.testBit bit
  let (x2, z2, x3, z3) :=
    if s.swap != k then (s.x3, s.z3, s.x2, s.z2) else (s.x2, s.z2, s.x3, s.z3)
  let a := (x2 + z2) % p
  let aa := a * a % p
  let b := fieldSub p x2 z2
  let bb := b * b % p
  let e := fieldSub p aa bb
  let c := (x3 + z3) % p
  let d := fieldSub p x3 z3
  let da := d * a % p
  let cb := c * b % p
  ⟨aa * bb % p, e * (aa + a24 * e) % p,
    (da + cb) ^ 2 % p, u * (fieldSub p da cb) ^ 2 % p, k⟩

def montgomeryPublic (p a24 u bits scalar : Nat) : Nat :=
  let s := (List.range bits).reverse.foldl (montgomeryStep p a24 u scalar) ⟨1, 0, u, 1, false⟩
  let (x, z) := if s.swap then (s.x3, s.z3) else (s.x2, s.z2)
  x * fieldInv p z % p

/-- RFC 7748 Sections 6.1 and 6.2: public keys use the fixed u coordinates
nine and five, then the canonical little-endian output of the functions. -/
def x25519Public (priv : Bytes) : Bytes :=
  natBytesLE 32 (montgomeryPublic prime25519 121665 9 255 (prune25519 priv))

def x448Public (priv : Bytes) : Bytes :=
  natBytesLE 56 (montgomeryPublic prime448 39081 5 448 (prune448 priv))

/-- The complete affine Edwards addition law, RFC 8032 Section 3. -/
def edwardsAdd (p a d : Nat) (left right : Nat × Nat) : Nat × Nat :=
  let (x, y) := left
  let (u, v) := right
  let t := d * x * u * y * v % p
  ((x * v + u * y) * fieldInv p (1 + t) % p,
    fieldSub p (y * v) (a * x * u) * fieldInv p (fieldSub p 1 t) % p)

def edwardsMul (p a d n : Nat) (q : Nat × Nat) : Nat × Nat :=
  if h : n = 0 then (0, 1) else
    let half := edwardsMul p a d (n / 2) q
    let twice := edwardsAdd p a d half half
    if n % 2 = 0 then twice else edwardsAdd p a d twice q
termination_by n
decreasing_by omega

/-- RFC 8032 Tables 1 and 2: Edwards curve constants and base points. -/
def ed25519D : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

def ed25519Base : Nat × Nat :=
  (15112221349535400772501151409588531511454012693041857206046113283949847762202,
   46316835694926478169428394003475163141307993866256225615783033603165251855960)

def ed448Base : Nat × Nat :=
  (224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
   298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660)

/-- RFC 8032 Sections 5.1.2 and 5.2.2: y in little-endian form and the
parity of x in the most significant bit of the final octet. -/
def edwardsEncoding (size : Nat) (q : Nat × Nat) : Bytes :=
  natBytesLE size (q.2 + (q.1 % 2) * 2 ^ (8 * size - 1))

/-- RFC 8032 Sections 5.1.5 and 5.2.5: hash the seed, prune the low half,
multiply the specified base point, and encode it. -/
def ed25519Public (priv : Bytes) : Bytes :=
  edwardsEncoding 32
    (edwardsMul prime25519 (prime25519 - 1) ed25519D
      (prune25519 ((ed25519KeyHash priv).take 32)) ed25519Base)

def ed448Public (priv : Bytes) : Bytes :=
  edwardsEncoding 57
    (edwardsMul prime448 1 (prime448 - 39081)
      (prune448 ((ed448KeyHash priv).take 57)) ed448Base)

/-- The public key belonging to the private key, from SEC 1 Section 3.2.1,
RFC 7748 Section 6, and RFC 8032 Sections 5.1.5 and 5.2.5. -/
def keyPairMatches : KeyKind → Bytes → Bytes → Prop
  | .ec c, priv, pub =>
      priv.length = c.privateKeyLength ∧ 1 ≤ beValue priv ∧ beValue priv < c.order ∧
      ∃ q, ecMul c (beValue priv) (some c.basePoint) = some q ∧ EcPointEncoding c q pub
  | .curve .x25519, priv, pub => priv.length = 32 ∧ pub.length = 32 ∧
      (littleEndianValue pub % 2 ^ 255) % prime25519 = littleEndianValue (x25519Public priv)
  | .curve .x448, priv, pub => priv.length = 56 ∧ pub.length = 56 ∧
      littleEndianValue pub % prime448 = littleEndianValue (x448Public priv)
  | .curve .ed25519, priv, pub => priv.length = 32 ∧ pub = ed25519Public priv
  | .curve .ed448, priv, pub => priv.length = 57 ∧ pub = ed448Public priv

/-- An alternate presentation of the specified mathematics must prove that
its predicates have exactly the meanings above. It cannot choose which
keys or points count as valid. -/
structure KeyMath where
  pairMatches : KeyKind → Bytes → Bytes → Prop
  ecPointValid : Curve → Bytes → Prop
  pairMatches_spec : ∀ k priv pub, pairMatches k priv pub ↔ keyPairMatches k priv pub
  ecPointValid_spec : ∀ c pub, ecPointValid c pub ↔ ecPointIsValid c pub

def standardKeyMath : KeyMath where
  pairMatches := keyPairMatches
  ecPointValid := ecPointIsValid
  pairMatches_spec := fun _ _ _ => Iff.rfl
  ecPointValid_spec := fun _ _ => Iff.rfl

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
      -- RFC 8017 Appendix C requires present RSASSA-PSS-params.
      -- RFC 4055 Section 3.1's absence exception is for SubjectPublicKeyInfo.
      | .rsaPss =>
          a.parameters = none ∨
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
  privateKeyAlgorithm carries them, `none` for a syntactic reading with
  absent parameters (rejected by `AlgMust`); the RSAPrivateKey; and the publicKey field read as an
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

/-- RFC 7748 Sections 5 and 6, through RFC 8410 Section 7: generated
X25519 and X448 public keys use the canonical output of encodeUCoordinate.
Receivers also accept equivalent noncanonical u encodings, so this cannot
be represented as a decoder rejection or a mathematical pair mismatch. -/
def OakGeneratorRules (k : RawOak) : Prop :=
  ∀ bits t priv, k.publicKey = some bits → Encodes .ber t k.privateKey →
    OctetStr .ber .universal 4 t priv →
    (classify k.privateKeyAlgorithm.algorithm = .curve .x25519 → bitsToBytes bits = x25519Public priv) ∧
    (classify k.privateKeyAlgorithm.algorithm = .curve .x448 → bitsToBytes bits = x448Public priv)

/-! ## 9. Formats and conformance -/

/-- A format: which octets denote which value, and which error codes a decoder
may report for an input (`must`: a MUST rule is broken; `may`: a check the
RFCs leave to the implementation fails). -/
structure Format (V : Type) where
  denotes : Rules → Bytes → V → Prop
  must : Rules → Bytes → Error → Prop
  may : Rules → Bytes → Error → Prop
  equiv : V → V → Prop
  /-- Encoding obligations that do not restrict receivers, such as the
  canonical public outputs in RFC 7748 Section 5. -/
  generatorRules : Rules → Bytes → V → Prop := fun _ _ _ => True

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
denotes `v`, breaks no MUST rule, fails no check except those listed in
`generatorMayTrigger`, and meets the generator-only encoding rules
(including RFC 7748 Section 5 canonical output). -/
def Format.Generated {V : Type} (F : Format V) (r : Rules) (v : V) (b : Bytes) : Prop :=
  F.denotes r b v ∧ (∀ e, ¬ F.must r b e) ∧ (∀ e, F.may r b e → generatorMayTrigger e) ∧
    F.generatorRules r b v

/-! ### The formats -/

/-- OneAsymmetricKey / PrivateKeyInfo (RFC 5958 Section 2, RFC 5208
Section 5). -/
def oneAsymmetricKey (km : KeyMath) (reg : Charsets.Iso2022.Register) :
    Format OneAsymmetricKey where
  denotes r b v := ∃ t, Encodes r t b ∧ OakTlv r reg t v.raw ∧ MaterialOf r v.raw v.material
  must r b e := LayerMust r (OakTlv r reg) (OakMust r) b e
  may r b e := LayerMay r (OakTlv r reg) (OakMay km r) b e
  equiv := OneAsymmetricKey.Equiv
  generatorRules _ _ v := OakGeneratorRules v.raw

/-- AsymmetricKeyPackage (RFC 5958 Section 2). -/
def asymmetricKeyPackage (km : KeyMath) (reg : Charsets.Iso2022.Register) :
    Format (List OneAsymmetricKey) where
  denotes r b vs := ∃ t ts, Encodes r t b ∧ t = .cons .universal 16 ts ∧
    List.Forall₂ (fun x v => OakTlv r reg x v.raw ∧ MaterialOf r v.raw v.material) ts vs
  must r b e := LayerMust r (PackageTlv r reg)
    (fun ks e => (e = .emptyPackage ∧ ks = []) ∨ ∃ k ∈ ks, OakMust r k e) b e
  may r b e := LayerMay r (PackageTlv r reg) (fun ks e => ∃ k ∈ ks, OakMay km r k e) b e
  equiv := List.Forall₂ OneAsymmetricKey.Equiv
  generatorRules _ _ vs := ∀ v ∈ vs, OakGeneratorRules v.raw

/-- EncryptedPrivateKeyInfo (RFC 5958 Section 3, RFC 5208 Section 6). The
encryption algorithm set is open (KeyEncryptionAlgorithms, "Extensible");
these RFCs put no rule on the outer value beyond its syntax. -/
def encryptedPrivateKeyInfo (reg : Charsets.Iso2022.Register) :
    Format EncryptedPrivateKeyInfo where
  denotes r b v := ∃ t, Encodes r t b ∧ EpkiTlv r reg t v
  must r b e := LayerMust r (EpkiTlv r reg) (fun _ _ => False) b e
  may _ _ _ := False
  equiv := (· = ·)

/-- A key-encryption algorithm's decryption (RFC 8018 and others; outside
these RFCs). -/
structure Decryption where
  decrypt : AlgId → Bytes → Option Bytes

/-- RFC 5958 Section 3: encryptedData is the encryption of the encoded
PrivateKeyInfo; "receivers MUST support BER", so the plaintext is read as BER
(which includes DER). -/
def EncryptedHolds (km : KeyMath) (reg : Charsets.Iso2022.Register) (dec : Decryption)
    (v : EncryptedPrivateKeyInfo) (k : OneAsymmetricKey) : Prop :=
  ∃ pt, dec.decrypt v.encryptionAlgorithm v.encryptedData = some pt ∧
    (oneAsymmetricKey km reg).Acceptable .ber pt k

/-- RFC 5958 Section 3, steps 1 and 2: a generator encrypts a conforming
PrivateKeyInfo encoding. Syntactic plaintext acceptance alone would allow
invalid key values that a permissive decoder is allowed to return. The
decryption operation belongs to the selected encryption algorithm. -/
def EncryptedGenerated (km : KeyMath) (reg : Charsets.Iso2022.Register) (dec : Decryption)
    (v : EncryptedPrivateKeyInfo) (k : OneAsymmetricKey) (r : Rules) (b : Bytes) : Prop :=
  (encryptedPrivateKeyInfo reg).Generated r v b ∧
  ∃ pt, dec.decrypt v.encryptionAlgorithm v.encryptedData = some pt ∧
    (oneAsymmetricKey km reg).Generated .ber k pt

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
def Pkcs8MediaType (km : KeyMath) (reg : Charsets.Iso2022.Register) (v : OneAsymmetricKey)
    (b : Bytes) : Prop :=
  (oneAsymmetricKey km reg).Generated .der v b

/-- RFC 8017 Appendix C: "When id-sha1, id-sha224, id-sha256, id-sha384,
id-sha512, id-sha512-224, and id-sha512-256 are used in an
AlgorithmIdentifier, the parameters (which are optional) SHOULD be omitted"
(B.1: "should generally be omitted"). -/
def HashParamsRecommended (h : AlgId) : Prop := digestOf h ≠ none → h.parameters = none

/-- RFC 8017 B.1 and RFC 6234: digest output lengths in octets. -/
def Digest.outputLength : Digest → Nat
  | .sha1 => 20
  | .sha224 | .sha512_224 => 28
  | .sha256 | .sha512_256 => 32
  | .sha384 => 48
  | .sha512 => 64

/-- The SHOULD and RECOMMENDED rules for RSASSA-PSS-params written under DER:
hashAlgorithm and the HashAlgorithm inside the id-mgf1 parameters without
parameters (RFC 8017 Appendix C and B.1, as `HashParamsRecommended`); and
RFC 8017 A.2.3: "For MGF1 ... it is RECOMMENDED that the underlying hash
function be the same as the one identified by hashAlgorithm". Under DER a
component equal to its DEFAULT is not written (X.690 11.5), so the defaults
`sha1` and `mgf1SHA1` (whose hash carries NULL parameters, A.2.1) never
appear in the output and are exempt from the parameters rule. RFC 4055
Section 3.1 recommends a salt length equal to the hash output length. -/
def PssRecommended (p : PssParams) : Prop :=
  (p.hashAlgorithm = sha1Default ∨ HashParamsRecommended p.hashAlgorithm) ∧
  (p.maskGenAlgorithm = mgf1Sha1Default ∨
    ∀ h, Mgf1HashOf p.maskGenAlgorithm h → HashParamsRecommended h) ∧
  (p.maskGenAlgorithm.algorithm = oidMgf1 →
    ∀ h, Mgf1HashOf p.maskGenAlgorithm h → h.algorithm = p.hashAlgorithm.algorithm) ∧
  (∀ d, digestOf p.hashAlgorithm = some d → p.saltLength = (d.outputLength : Int))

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

/-- RFC 5958 Section 2 and RFC 5915 Sections 3 and 4: a package's elements
have the same generator recommendations as individual keys. -/
def PackageRecommended (r : Rules) (vs : List OneAsymmetricKey) : Prop :=
  r = .der ∧ ∀ v ∈ vs, OakRecommended r v

/-- RFC 5958 Section 3, step 1: DER is recommended for the plaintext. -/
def EncryptedRecommended (plaintextRules : Rules) : Prop := plaintextRules = .der

/-- RFC 5958 Section 3, step 1, and the contained key's recommendations.
The DER obligation here concerns the octets that were encrypted. -/
def EncryptedPlaintextRecommended (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (dec : Decryption)
    (v : EncryptedPrivateKeyInfo) : Prop :=
  ∃ pt k, dec.decrypt v.encryptionAlgorithm v.encryptedData = some pt ∧
    (oneAsymmetricKey km reg).Generated .der k pt ∧ OakRecommended .der k

/-! ### Receivers -/

/-- RFC 5958 Section 2: "receivers MUST support BER [X.690], which also
includes DER". A conforming receiver of OneAsymmetricKey / PrivateKeyInfo is
a BER decoder. `reg` is the International Register as the receiver holds
it, for the string types that the entries of `Charsets.Iso2022.held` do not
define in full: it agrees with those entries and is sound. -/
def OakReceiver (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (dec : Bytes → Except Error OneAsymmetricKey) : Prop :=
  reg.Extends ∧ reg.Sound ∧ (oneAsymmetricKey km reg).Decoder .ber dec

/-- RFC 5958 Section 2, the same rule for AsymmetricKeyPackage. -/
def PackageReceiver (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (dec : Bytes → Except Error (List OneAsymmetricKey)) : Prop :=
  reg.Extends ∧ reg.Sound ∧ (asymmetricKeyPackage km reg).Decoder .ber dec

/-- RFC 5958 Section 3 step 1 imposes BER support on the plaintext, not
the outer EncryptedPrivateKeyInfo. The outer syntax has no specified
mandatory receiver encoding profile; both rule sets are represented. -/
def EpkiReceiver (reg : Charsets.Iso2022.Register)
    (dec : Bytes → Except Error EncryptedPrivateKeyInfo) : Prop :=
  reg.Extends ∧ reg.Sound ∧ ∃ r, (encryptedPrivateKeyInfo reg).Decoder r dec

/-- RFC 5915 Section 4: receivers "SHOULD be prepared to handle Basic Encoding
Rules (BER) [X.690] and DER". BER handling is a SHOULD, so a stand-alone
ECPrivateKey decoder conforms under either rule set. -/
def EcKeyReceiver (km : KeyMath) (dec : Bytes → Except Error EcKeyValue) : Prop :=
  ∃ r, (ecPrivateKey km).Decoder r dec

/-! ### Register-defined strings: examples -/

/-- A TeletexString that designates entry 102 as G0, where X.690 (2002)
Table 3 has it already, is BER and is not DER (11.4). So is one that
designates entry 103 as G1 where the entry has a sequence for G0. Neither
depends on the register a receiver holds. -/
example (reg : Charsets.Iso2022.Register) :
    CharacterContent .ber reg 20 [0x1B, 0x28, 0x75, 0x41] ∧
    ¬ CharacterContent .der reg 20 [0x1B, 0x28, 0x75, 0x41] ∧
    CharacterContent .der reg 20 [0x41] ∧
    CharacterContent .ber reg 20 [0x1B, 0x29, 0x76, 0x0E, 0x21] ∧
    ¬ CharacterContent .der reg 20 [0x1B, 0x29, 0x76, 0x0E, 0x21] ∧
    CharacterContent .der reg 20 [0x1B, 0x28, 0x76, 0x21] := by
  simp only [CharacterContent]
  decide +kernel

/-- The same for GeneralString, GraphicString and ObjectDescriptor read with
the entries held: the assumed ESC 2/8 4/2 of X.690 (2002) Table 3 written
out is BER and is not DER. -/
example :
    CharacterContent .ber Charsets.Iso2022.held 27 [0x1B, 0x28, 0x42, 0x41] ∧
    ¬ CharacterContent .der Charsets.Iso2022.held 27 [0x1B, 0x28, 0x42, 0x41] ∧
    CharacterContent .ber Charsets.Iso2022.held 25 [0x1B, 0x28, 0x42, 0x41] ∧
    ¬ CharacterContent .der Charsets.Iso2022.held 25 [0x1B, 0x28, 0x42, 0x41] ∧
    ¬ CharacterContent .der Charsets.Iso2022.held 7 [0x1B, 0x28, 0x42, 0x41] ∧
    CharacterContent .der Charsets.Iso2022.held 7 [0x41] := by
  simp only [CharacterContent]
  decide +kernel

/-! ### RFC 8410 section 10.3 private-key examples

Compare the complete DER encodings, including the nested private OCTET
STRING, implicit tags, attribute SET and the public BIT STRING's unused
bit octet. The seed and public key are the octets printed in the RFC.
-/

private def exampleEd25519Seed : Bytes :=
  [0xD4, 0xEE, 0x72, 0xDB, 0xF9, 0x13, 0x58, 0x4A,
   0xD5, 0xB6, 0xD8, 0xF1, 0xF7, 0x69, 0xF8, 0xAD,
   0x3A, 0xFE, 0x7C, 0x28, 0xCB, 0xF1, 0xD4, 0xFB,
   0xE0, 0x97, 0xA8, 0x8F, 0x44, 0x75, 0x58, 0x42]

private def exampleEd25519Public : Bytes :=
  [0x19, 0xBF, 0x44, 0x09, 0x69, 0x84, 0xCD, 0xFE,
   0x85, 0x41, 0xBA, 0xC1, 0x67, 0xDC, 0x3B, 0x96,
   0xC8, 0x50, 0x86, 0xAA, 0x30, 0xB6, 0xB6, 0xCB,
   0x0C, 0x5C, 0x38, 0xAD, 0x70, 0x31, 0x66, 0xE1]

private def exampleEd25519Algorithm : Tlv :=
  .cons .universal 16 [.prim .universal 6 oidEd25519.content]

/-- RFC 8410 section 10.3: PrivateKeyInfo with no public key. -/
example :
    (Tlv.cons .universal 16 [
      .prim .universal 2 [0], exampleEd25519Algorithm,
      .prim .universal 4 ([4, 32] ++ exampleEd25519Seed)]).der =
    some ([0x30, 0x2E, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03,
      0x2B, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20] ++ exampleEd25519Seed) := by
  decide +kernel

/-- RFC 8410 section 10.3: version two with the Curdle Chairs attribute
and public key, exactly as encoded in the second published example. -/
example :
    (Tlv.cons .universal 16 [
      .prim .universal 2 [1], exampleEd25519Algorithm,
      .prim .universal 4 ([4, 32] ++ exampleEd25519Seed),
      .cons .contextSpecific 0 [
        .cons .universal 16 [
          .prim .universal 6 (Oid.content ⟨[1, 2, 840, 113549, 1, 9, 9, 20]⟩),
          .cons .universal 17 [.prim .universal 12 "Curdle Chairs".toUTF8.toList]]],
      .prim .contextSpecific 1 (0 :: exampleEd25519Public)]).der =
    some ([0x30, 0x72, 0x02, 0x01, 0x01, 0x30, 0x05, 0x06, 0x03,
      0x2B, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20] ++ exampleEd25519Seed ++
      [0xA0, 0x1F, 0x30, 0x1D, 0x06, 0x0A, 0x2A, 0x86, 0x48, 0x86,
       0xF7, 0x0D, 0x01, 0x09, 0x09, 0x14, 0x31, 0x0F, 0x0C, 0x0D] ++
      "Curdle Chairs".toUTF8.toList ++ [0x81, 0x21, 0x00] ++ exampleEd25519Public) := by
  decide +kernel

/-- RFC 8410 section 3: the examples' parameters are absent, never NULL. -/
example :
    ¬ AlgMust .der ⟨oidEd25519, none⟩ .algorithmParameters ∧
    AlgMust .der ⟨oidEd25519, some nullTlv⟩ .algorithmParameters := by
  have classified : classify oidEd25519 = .curve .ed25519 := by decide +kernel
  simp only [AlgMust, classified]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- RFC 7748 section 6.1: Alice's public key is derived from her
published private scalar, including scalar pruning and little-endian output. -/
example : x25519Public
    [0x77, 0x07, 0x6D, 0x0A, 0x73, 0x18, 0xA5, 0x7D,
     0x3C, 0x16, 0xC1, 0x72, 0x51, 0xB2, 0x66, 0x45,
     0xDF, 0x4C, 0x2F, 0x87, 0xEB, 0xC0, 0x99, 0x2A,
     0xB1, 0x77, 0xFB, 0xA5, 0x1D, 0xB9, 0x2C, 0x2A] =
    [0x85, 0x20, 0xF0, 0x09, 0x89, 0x30, 0xA7, 0x54,
     0x74, 0x8B, 0x7D, 0xDC, 0xB4, 0x3E, 0xF7, 0x5A,
     0x0D, 0xBF, 0x3A, 0x0D, 0x26, 0x38, 0x1A, 0xF4,
     0xEB, 0xA4, 0xA9, 0x8E, 0xAA, 0x9B, 0x4E, 0x6A] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- RFC 8032 section 7.1: the first Ed25519 seed/public-key example
checks SHA-512 seed expansion, pruning, scalar multiplication and encoding. -/
example : ed25519Public
    [0x9D, 0x61, 0xB1, 0x9D, 0xEF, 0xFD, 0x5A, 0x60,
     0xBA, 0x84, 0x4A, 0xF4, 0x92, 0xEC, 0x2C, 0xC4,
     0x44, 0x49, 0xC5, 0x69, 0x7B, 0x32, 0x69, 0x19,
     0x70, 0x3B, 0xAC, 0x03, 0x1C, 0xAE, 0x7F, 0x60] =
    [0xD7, 0x5A, 0x98, 0x01, 0x82, 0xB1, 0x0A, 0xB7,
     0xD5, 0x4B, 0xFE, 0xD3, 0xC9, 0x64, 0x07, 0x3A,
     0x0E, 0xE1, 0x72, 0xF3, 0xDA, 0xA6, 0x23, 0x25,
     0xAF, 0x02, 0x1A, 0x68, 0xF7, 0x07, 0x51, 0x1A] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- RFC 7748 section 6.2: Alice's X448 public key, including the full
fifty-six-octet scalar and output encoding. -/
example : x448Public
    [0x9A, 0x8F, 0x49, 0x25, 0xD1, 0x51, 0x9F, 0x57,
     0x75, 0xCF, 0x46, 0xB0, 0x4B, 0x58, 0x00, 0xD4,
     0xEE, 0x9E, 0xE8, 0xBA, 0xE8, 0xBC, 0x55, 0x65,
     0xD4, 0x98, 0xC2, 0x8D, 0xD9, 0xC9, 0xBA, 0xF5,
     0x74, 0xA9, 0x41, 0x97, 0x44, 0x89, 0x73, 0x91,
     0x00, 0x63, 0x82, 0xA6, 0xF1, 0x27, 0xAB, 0x1D,
     0x9A, 0xC2, 0xD8, 0xC0, 0xA5, 0x98, 0x72, 0x6B] =
    [0x9B, 0x08, 0xF7, 0xCC, 0x31, 0xB7, 0xE3, 0xE6,
     0x7D, 0x22, 0xD5, 0xAE, 0xA1, 0x21, 0x07, 0x4A,
     0x27, 0x3B, 0xD2, 0xB8, 0x3D, 0xE0, 0x9C, 0x63,
     0xFA, 0xA7, 0x3D, 0x2C, 0x22, 0xC5, 0xD9, 0xBB,
     0xC8, 0x36, 0x64, 0x72, 0x41, 0xD9, 0x53, 0xD4,
     0x0C, 0x5B, 0x12, 0xDA, 0x88, 0x12, 0x0D, 0x53,
     0x17, 0x7F, 0x80, 0xE5, 0x32, 0xC4, 0x1F, 0xA0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- RFC 8032 section 7.4: the first Ed448 seed/public-key example checks
SHAKE256 expansion, pruning, scalar multiplication and all fifty-seven output octets. -/
example : ed448Public
    [0x6C, 0x82, 0xA5, 0x62, 0xCB, 0x80, 0x8D, 0x10,
     0xD6, 0x32, 0xBE, 0x89, 0xC8, 0x51, 0x3E, 0xBF,
     0x6C, 0x92, 0x9F, 0x34, 0xDD, 0xFA, 0x8C, 0x9F,
     0x63, 0xC9, 0x96, 0x0E, 0xF6, 0xE3, 0x48, 0xA3,
     0x52, 0x8C, 0x8A, 0x3F, 0xCC, 0x2F, 0x04, 0x4E,
     0x39, 0xA3, 0xFC, 0x5B, 0x94, 0x49, 0x2F, 0x8F,
     0x03, 0x2E, 0x75, 0x49, 0xA2, 0x00, 0x98, 0xF9, 0x5B] =
    [0x5F, 0xD7, 0x44, 0x9B, 0x59, 0xB4, 0x61, 0xFD,
     0x2C, 0xE7, 0x87, 0xEC, 0x61, 0x6A, 0xD4, 0x6A,
     0x1D, 0xA1, 0x34, 0x24, 0x85, 0xA7, 0x0E, 0x1F,
     0x8A, 0x0E, 0xA7, 0x5D, 0x80, 0xE9, 0x67, 0x78,
     0xED, 0xF1, 0x24, 0x76, 0x9B, 0x46, 0xC7, 0x06,
     0x1B, 0xD6, 0x78, 0x3D, 0xF1, 0xE5, 0x0F, 0x6C,
     0xD1, 0xFA, 0x1A, 0xBE, 0xAF, 0xE8, 0x25, 0x61, 0x80] := by
  decide +kernel

end Keys
