import CryptoSpec.Ecdsa
import CryptoSpec.Ed25519
import CryptoSpec.Ed448
import X509.Spec.ProtoSpec
import X509.Spec.ProtoSpec.Tail10

section

/-!
# Signature and public key algorithms (RFC 5280 4.1.1.2, 4.1.1.3, 4.1.2.7)

RFC 5280 delegates the algorithm identifiers, their parameters, the
encoding of public keys and signature values, and signature verification
to the algorithm RFCs. This file states them from RFC 3279 (MD2, MD5 and
SHA-1 with RSA, DSA and ECDSA; RSA and DSA keys), RFC 4055 (RSASSA-PSS and
PKCS #1 v1.5 with SHA-2; the RSASSA-PSS key), RFC 5480 (elliptic curve
keys), RFC 5758 (DSA and ECDSA with SHA-2) and RFC 8410 (Ed25519 and
Ed448), and binds verification to the reference algorithms of the shared
crypto specification (`CryptoSpec`): RSASSA-PKCS1-v1_5 and RSASSA-PSS
verification of RFC 8017 8.2.2 and 8.1.2, ECDSA verification of FIPS 186-4
6.4 (SEC 1 4.1.4), and Ed25519 and Ed448 verification of RFC 8032 5.1.7
and 5.2.7. A verdict on a signature with one of these algorithms is the
reference algorithm's verdict.

| RFC section | Rule | Definition |
| --- | --- | --- |
| RFC 3279 2.2.1; RFC 4055 5 | md2/md5/sha-1WithRSAEncryption carry NULL parameters; sha224/256/384/512WithRSAEncryption carry NULL and are accepted with absent parameters | `DigestAlgorithm.rsaOid`, `SignatureAlgorithm.Of.pkcs1Legacy`, `SignatureAlgorithm.Of.pkcs1Sha2` |
| RFC 3279 2.2.2; RFC 5758 3.1 | DSA with SHA-1, SHA-224, SHA-256 omit the parameters | `DigestAlgorithm.dsaOid`, `SignatureAlgorithm.Of.dsa` |
| RFC 3279 2.2.3; RFC 5758 3.2 | ECDSA with SHA-1 and SHA-2 omit the parameters; the signature is a DER Ecdsa-Sig-Value | `DigestAlgorithm.ecdsaOid`, `SignatureAlgorithm.Of.ecdsa`, `EcdsaSigValue` |
| RFC 4055 2.1, 2.2 | the PSS hash functions are SHA-1 and SHA-2; NULL and absent hash parameters are both accepted; the mask generation function is MGF1 | `DigestAlgorithm.PssHash`, `HashIdentifier`, `oidMgf1` |
| RFC 4055 3.1 | RSASSA-PSS-params with defaults SHA-1, MGF1 with SHA-1, salt 20, trailer 1; explicit SHA-1, MGF1-SHA-1 and trailer 1 are accepted; the trailer is 1; parameters are present on a signature | `PssParams`, `PssParams.Encodes`, `SignatureAlgorithm.Of.pss` |
| RFC 3279 2.3.1; RFC 4055 1.2; RFC 8017 A.1.1 | an RSA key is a DER RSAPublicKey; rsaEncryption carries NULL; id-RSASSA-PSS carries absent parameters or RSASSA-PSS-params | `PublicKey.Of.rsa`, `PublicKey.Of.rsaPss` |
| RFC 4055 1.2, 3.3 | an id-RSASSA-PSS key is used only for RSASSA-PSS, with the key's hash, MGF and trailer, and a salt at least the key's | `KeyFits` |
| RFC 3279 2.3.2 | a DSA key is a DER INTEGER, with Dss-Parms or absent parameters | `PublicKey.Of.dsa` |
| RFC 5480 2.1.1, 2.2 | id-ecPublicKey carries a namedCurve; the key is an ECPoint whose first octet is 2, 3 or 4; uncompressed points are supported and compressed points may be | `PublicKey.Of.ec`, `VerifierChoices.compressedPoints`, `ecPoint` |
| RFC 8410 3, 4, 6 | id-Ed25519 and id-Ed448 carry no parameters; the key and the signature are their octets in the BIT STRING | `PublicKey.Of.ed25519`, `PublicKey.Of.ed448`, `SignatureAlgorithm.Of.ed25519`, `SignatureAlgorithm.Of.ed448` |
| RFC 4055 3.2; RFC 5480 2.2 | octet strings become bit strings most significant bit first | `octetBits` |
| RFC 5280 4.1.1.3; RFC 8017 8.1.2, 8.2.2; FIPS 186-4 6.4; RFC 8032 5.1.7, 5.2.7 | the signature is verified over the DER tbsCertificate by the algorithm's reference | `ReferenceAccepts`, `SignatureVerifies` |

Left to the implementation, as the RFCs leave them: which algorithms it
supports (RFC 5280 4.1.1.2: "other signature algorithms MAY also be
supported"; for RSASSA-PSS, SHA-1 MUST be supported and the others MAY, by
RFC 4055 3), the RFC 8032 5.1.7 and 5.2.7 choice of group equation, and support
for compressed points (RFC 5480 2.2).

Algorithms named here with no reference in `CryptoSpec`, whose verdict is
still the implementation's input (`Referenced` is false for them): MD2
(RFC 1319) and MD5 (RFC 1321) with RSA, SHA-224 in any algorithm, DSA (FIPS
186), and ECDSA on named curves other than secp256r1, secp384r1 and
secp521r1. Their identifiers, parameters and key types are checked. The
GOST algorithms of RFC 4491 are not stated.
-/

namespace X509Spec.Algorithms

open Classical

/- No RFC rule: the octets of this spec as the crypto specification's octets -/
def toWire (b : Bytes) : Wire.Bytes := b.map fun x => Wire.byte x.toNat

/- RFC text (verbatim):
RFC 4055 3.2:
   To convert a signature value to a bit string, the most significant
   bit of the first octet of the signature value SHALL become the first
   bit of the bit string, and so on through the least significant bit of
   the last octet of the signature value, which SHALL become the last
   bit of the bit string.

RFC 5480 2.2:
      o The elliptic curve public key (a value of type ECPoint that is
        an OCTET STRING) is mapped to a subjectPublicKey (a value of
        type BIT STRING) as follows: the most significant bit of the
        OCTET STRING value becomes the most significant bit of the BIT
        STRING value, and so on; the least significant bit of the OCTET
        STRING becomes the least significant bit of the BIT STRING.
        Conversion routines are found in Sections 2.3.1 and 2.3.2 of
        [SEC1].

RFC 8410 6:
   The octet string representing the signature is encoded
   directly in the BIT STRING without adding any additional ASN.1
   wrapping.
-/
def octetBits (o : Bytes) : List Bool := o.flatMap Asn1Spec.octetBits

/-! ## Object identifiers -/

/- RFC text (verbatim):
RFC 3279 2.3.1:
   The OID rsaEncryption identifies RSA public keys.

      pkcs-1 OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840)
                     rsadsi(113549) pkcs(1) 1 }

      rsaEncryption OBJECT IDENTIFIER ::=  { pkcs-1 1}
-/
def oidRsaEncryption : Oid := ⟨[1, 2, 840, 113549, 1, 1, 1]⟩

/- RFC text (verbatim):
RFC 4055 3.1:
      id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }
-/
def oidRsassaPss : Oid := ⟨[1, 2, 840, 113549, 1, 1, 10]⟩

/- RFC text (verbatim):
RFC 4055 2.2:
   MGF1 is identified by the following object identifier:

      id-mgf1  OBJECT IDENTIFIER  ::=  { pkcs-1 8 }
-/
def oidMgf1 : Oid := ⟨[1, 2, 840, 113549, 1, 1, 8]⟩

/- RFC text (verbatim):
RFC 3279 2.3.2:
      id-dsa OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) us(840) x9-57(10040) x9cm(4) 1 }
-/
def oidDsa : Oid := ⟨[1, 2, 840, 10040, 4, 1]⟩

/- RFC text (verbatim):
RFC 5480 2.1.1:
     id-ecPublicKey OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }
-/
def oidEcPublicKey : Oid := ⟨[1, 2, 840, 10045, 2, 1]⟩

/- RFC text (verbatim):
RFC 5480 2.1.1.1:
     secp256r1 OBJECT IDENTIFIER ::= {
       iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
       prime(1) 7 }

     secp384r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 34 }

     secp521r1 OBJECT IDENTIFIER ::= {
       iso(1) identified-organization(3) certicom(132) curve(0) 35 }
-/
def oidSecp256r1 : Oid := ⟨[1, 2, 840, 10045, 3, 1, 7]⟩
def oidSecp384r1 : Oid := ⟨[1, 3, 132, 0, 34]⟩
def oidSecp521r1 : Oid := ⟨[1, 3, 132, 0, 35]⟩

/- RFC text (verbatim):
RFC 8410 3:
   id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
   id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
   id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
   id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
def oidEd25519 : Oid := ⟨[1, 3, 101, 112]⟩
def oidEd448 : Oid := ⟨[1, 3, 101, 113]⟩

/-! ## One-way hash functions -/

/- RFC text (verbatim):
RFC 3279 2.1:
   This section identifies one-way hash functions for use in the
   Internet X.509 PKI.  One-way hash functions are also called message
   digest algorithms.  SHA-1 is the preferred one-way hash function for
   the Internet X.509 PKI.  However, PEM uses MD2 for certificates [RFC
   1422] [RFC 1423] and MD5 is used in other legacy applications.  For
   these reasons, MD2 and MD5 are included in this profile.

RFC 4055 2.1:
   PKCS #1 version 2.1 [P1v2.1] supports four one-way hash functions for
   use with the RSASSA-PSS signature algorithm and the RSAES-OAEP key
   transport algorithm: SHA-1, SHA-256, SHA-384, and SHA-512 [SHA2].
   This document adds support for SHA-224 [SHA-224] with both the
   RSASSA-PSS and the RSAES-OAEP algorithms.
-/
inductive DigestAlgorithm where
  | md2 | md5 | sha1 | sha224 | sha256 | sha384 | sha512
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 3279 2.2.1:
      md2  OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) US(840) rsadsi(113549)
           digestAlgorithm(2) 2 }

      md5  OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) US(840) rsadsi(113549)
           digestAlgorithm(2) 5 }

      id-sha1  OBJECT IDENTIFIER ::= {
           iso(1) identified-organization(3) oiw(14) secsig(3)
           algorithms(2) 26 }

RFC 4055 2.1:
      id-sha224  OBJECT IDENTIFIER  ::=  {{ joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 4 }
      id-sha256  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 1 }
      id-sha384  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 2 }

      id-sha512  OBJECT IDENTIFIER  ::=  { joint-iso-itu-t(2)
                           country(16) us(840) organization(1) gov(101)
                           csor(3) nistalgorithm(4) hashalgs(2) 3 }
-/
def DigestAlgorithm.oid : DigestAlgorithm → Oid
  | .md2 => ⟨[1, 2, 840, 113549, 2, 2]⟩
  | .md5 => ⟨[1, 2, 840, 113549, 2, 5]⟩
  | .sha1 => ⟨[1, 3, 14, 3, 2, 26]⟩
  | .sha224 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 4]⟩
  | .sha256 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 1]⟩
  | .sha384 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 2]⟩
  | .sha512 => ⟨[2, 16, 840, 1, 101, 3, 4, 2, 3]⟩

/- No RFC rule: the hash functions with a reference in the crypto specification (FIPS 180-4 SHA-1 and SHA-2 but SHA-224) -/
def DigestAlgorithm.reference : DigestAlgorithm → Option CryptoSpec.SignatureHash
  | .sha1 => some .sha1
  | .sha256 => some .sha256
  | .sha384 => some .sha384
  | .sha512 => some .sha512
  | _ => none

/- RFC text (verbatim):
RFC 4055 2.1:
   While support for
   additional one-way hash functions could be added in the future, no
   other one-way hash functions are supported by this specification.

RFC 4055 2.2:
   The parameters field associated with id-mgf1 MUST have a
   hashAlgorithm value which identifies the hash function being used
   with MGF1.  This value MUST be sha1Identifier, sha224Identifier,
   sha256Identifier, sha384Identifier, or sha512Identifier, as specified
   in Section 2.1.
-/
/-- The hash functions RSASSA-PSS and MGF1 use: SHA-1 and SHA-2. -/
def DigestAlgorithm.PssHash (h : DigestAlgorithm) : Prop := h ≠ .md2 ∧ h ≠ .md5

/- RFC text (verbatim):
RFC 4055 2.1:
   There are two possible encodings for the AlgorithmIdentifier
   parameters field associated with these object identifiers.  The two
   alternatives arise from the loss of the OPTIONAL associated with the
   algorithm identifier parameters when the 1988 syntax for
   AlgorithmIdentifier was translated into the 1997 syntax.  Later the
   OPTIONAL was recovered via a defect report, but by then many people
   thought that algorithm parameters were mandatory.  Because of this
   history some implementations encode parameters as a NULL element
   while others omit them entirely.  The correct encoding is to omit the
   parameters field; however, when RSASSA-PSS and RSAES-OAEP were
   defined, it was done using the NULL parameters rather than absent
   parameters.

   All implementations MUST accept both NULL and absent parameters as
   legal and equivalent encodings.

   To be clear, the following algorithm identifiers are used when a NULL
   parameter MUST be present:

      sha1Identifier  AlgorithmIdentifier  ::=  { id-sha1, NULL }
      sha224Identifier  AlgorithmIdentifier  ::=  { id-sha224, NULL }
      sha256Identifier  AlgorithmIdentifier  ::=  { id-sha256, NULL }
      sha384Identifier  AlgorithmIdentifier  ::=  { id-sha384, NULL }
      sha512Identifier  AlgorithmIdentifier  ::=  { id-sha512, NULL }
-/
/-- The ASN.1 NULL value (X.690 8.8, text not in rfc-audit/rfc). -/
def nullDer : Node := .prim (Tag.univ 5) []

/- RFC text (verbatim):
RFC 4055 2.1:
   All implementations MUST accept both NULL and absent parameters as
   legal and equivalent encodings.
-/
/-- `d` is the AlgorithmIdentifier of the PSS or MGF1 hash `h`, with NULL
or absent parameters. -/
def HashIdentifier (d : Node) (h : DigestAlgorithm) : Prop :=
  h.PssHash ∧ (d = (AlgorithmIdentifier.mk h.oid none).der ∨
    d = (AlgorithmIdentifier.mk h.oid (some nullDer)).der)

/-! ## Signature algorithm identifiers -/

/- RFC text (verbatim):
RFC 3279 2.2.1:
      md2WithRSAEncryption OBJECT IDENTIFIER  ::=  {
          iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
          pkcs-1(1) 2  }

      md5WithRSAEncryption OBJECT IDENTIFIER  ::=  {
          iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
          pkcs-1(1) 4  }

      sha-1WithRSAEncryption OBJECT IDENTIFIER  ::=  {
          iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
          pkcs-1(1) 5  }

RFC 4055 6:
      sha224WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 14 }

      sha256WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 11 }

      sha384WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 12 }

      sha512WithRSAEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 13 }
-/
/-- The PKCS #1 v1.5 signature algorithm with each hash. -/
def DigestAlgorithm.rsaOid : DigestAlgorithm → Oid
  | .md2 => ⟨[1, 2, 840, 113549, 1, 1, 2]⟩
  | .md5 => ⟨[1, 2, 840, 113549, 1, 1, 4]⟩
  | .sha1 => ⟨[1, 2, 840, 113549, 1, 1, 5]⟩
  | .sha224 => ⟨[1, 2, 840, 113549, 1, 1, 14]⟩
  | .sha256 => ⟨[1, 2, 840, 113549, 1, 1, 11]⟩
  | .sha384 => ⟨[1, 2, 840, 113549, 1, 1, 12]⟩
  | .sha512 => ⟨[1, 2, 840, 113549, 1, 1, 13]⟩

/- RFC text (verbatim):
RFC 3279 2.2.2:
      id-dsa-with-sha1 OBJECT IDENTIFIER ::=  {
           iso(1) member-body(2) us(840) x9-57 (10040)
           x9cm(4) 3 }

RFC 5758 3.1:
   id-dsa-with-sha224 OBJECT IDENTIFIER  ::=  { joint-iso-ccitt(2)
       country(16) us(840) organization(1) gov(101) csor(3)
       algorithms(4) id-dsa-with-sha2(3) 1 }.

   When SHA-256 is used, the OID is:

   id-dsa-with-sha256 OBJECT IDENTIFIER  ::=  { joint-iso-ccitt(2)
       country(16) us(840) organization(1) gov(101) csor(3)
       algorithms(4) id-dsa-with-sha2(3) 2 }.
-/
/-- DSA with each hash it is defined with. -/
def DigestAlgorithm.dsaOid : DigestAlgorithm → Option Oid
  | .sha1 => some ⟨[1, 2, 840, 10040, 4, 3]⟩
  | .sha224 => some ⟨[2, 16, 840, 1, 101, 3, 4, 3, 1]⟩
  | .sha256 => some ⟨[2, 16, 840, 1, 101, 3, 4, 3, 2]⟩
  | _ => none

/- RFC text (verbatim):
RFC 3279 2.2.3:
      ansi-X9-62  OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) us(840) 10045 }

      id-ecSigType OBJECT IDENTIFIER  ::=  {
           ansi-X9-62 signatures(4) }

   ECDSA is used in conjunction with the SHA-1 one-way hash function.
   The ASN.1 object identifier used to identify ECDSA with SHA-1 is:

      ecdsa-with-SHA1  OBJECT IDENTIFIER ::= {
           id-ecSigType 1 }

RFC 5758 3.2:
   ecdsa-with-SHA224 OBJECT IDENTIFIER ::= { iso(1) member-body(2)
        us(840) ansi-X9-62(10045) signatures(4) ecdsa-with-SHA2(3) 1 }

   ecdsa-with-SHA256 OBJECT IDENTIFIER ::= { iso(1) member-body(2)
        us(840) ansi-X9-62(10045) signatures(4) ecdsa-with-SHA2(3) 2 }

   ecdsa-with-SHA384 OBJECT IDENTIFIER ::= { iso(1) member-body(2)
        us(840) ansi-X9-62(10045) signatures(4) ecdsa-with-SHA2(3) 3 }

   ecdsa-with-SHA512 OBJECT IDENTIFIER ::= { iso(1) member-body(2)
        us(840) ansi-X9-62(10045) signatures(4) ecdsa-with-SHA2(3) 4 }
-/
/-- ECDSA with each hash it is defined with. -/
def DigestAlgorithm.ecdsaOid : DigestAlgorithm → Option Oid
  | .sha1 => some ⟨[1, 2, 840, 10045, 4, 1]⟩
  | .sha224 => some ⟨[1, 2, 840, 10045, 4, 3, 1]⟩
  | .sha256 => some ⟨[1, 2, 840, 10045, 4, 3, 2]⟩
  | .sha384 => some ⟨[1, 2, 840, 10045, 4, 3, 3]⟩
  | .sha512 => some ⟨[1, 2, 840, 10045, 4, 3, 4]⟩
  | _ => none

/- RFC text (verbatim):
RFC 4055 3.1:
      RSASSA-PSS-params  ::=  SEQUENCE  {
         hashAlgorithm      [0] HashAlgorithm DEFAULT
                                   sha1Identifier,
         maskGenAlgorithm   [1] MaskGenAlgorithm DEFAULT
                                   mgf1SHA1Identifier,
         saltLength         [2] INTEGER DEFAULT 20,
         trailerField       [3] INTEGER DEFAULT 1  }

   The fields of type RSASSA-PSS-params have the following meanings:

      hashAlgorithm

         The hashAlgorithm field identifies the hash function.  It MUST
         be one of the algorithm identifiers listed in Section 2.1, and
         the default hash function is SHA-1.

      maskGenAlgorithm

         The maskGenAlgorithm field identifies the mask generation
         function.  The default mask generation function is MGF1 with
         SHA-1.

      saltLength

         The saltLength field is the octet length of the salt.

      trailerField

         The trailerField field is an integer.  It provides
         compatibility with IEEE Std 1363a-2004 [P1363A].  The value
         MUST be 1, which represents the trailer field with hexadecimal
         value 0xBC.  Other trailer fields, including the trailer field
         composed of HashID concatenated with 0xCC that is specified in
         IEEE Std 1363a, are not supported.
-/
/-- RSASSA-PSS-params: the hash, MGF1's hash and the salt length. The
trailer field is always 1. -/
structure PssParams where
  /-- hashAlgorithm: the hash function. -/
  hash : DigestAlgorithm
  /-- maskGenAlgorithm: MGF1 with this hash function. -/
  mgfHash : DigestAlgorithm
  /-- saltLength: the octet length of the salt. -/
  saltLength : Nat
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4055 3.1:
      hashAlgorithm

         Implementations that perform signature generation MUST omit the
         hashAlgorithm field when SHA-1 is used, indicating that the
         default algorithm was used.
         Implementations that perform signature validation MUST
         recognize both the sha1Identifier algorithm identifier and an
         absent hashAlgorithm field as an indication that SHA-1 was
         used.

      maskGenAlgorithm

         Implementations MUST support MGF1.  MGF1
         requires a one-way hash function that is identified in the
         parameters field of the MGF1 algorithm identifier.

         The MGF1 algorithm identifier is comprised of the id-mgf1
         object identifier and a parameter that contains the algorithm
         identifier of the one-way hash function employed with MGF1.
         The SHA-1 algorithm identifier is comprised of the id-sha1
         object identifier and an (optional) parameter of NULL.
         Implementations that perform signature generation MUST omit the
         maskGenAlgorithm field when MGF1 with SHA-1 is used, indicating
         that the default algorithm was used.

         Although mfg1SHA1Identifier is defined as the default value for
         this field, implementations MUST accept both the default value
         encoding (i.e., an absent field) and mfg1SHA1Identifier to be
         explicitly present in the encoding.

      trailerField

         Implementations that
         perform signature generation MUST omit the trailerField field,
         indicating that the default trailer field value was used.
         Implementations that perform signature validation MUST
         recognize both a present trailerField field with value 1 and an
         absent trailerField field.

RFC 4055 2.2:
   One mask generation function is used with the RSASSA-PSS signature
   algorithm and the RSAES-OAEP key transport algorithm: MGF1 [P1v2.1].
   No other mask generation functions are supported by this
   specification.

RFC 4055 6:
   PKIX1-PSS-OAEP-Algorithms
        { iso(1) identified-organization(3) dod(6)
          internet(1) security(5) mechanisms(5) pkix(7) id-mod(0)
          id-mod-pkix1-rsa-pkalgs(33) }

      DEFINITIONS EXPLICIT TAGS ::= BEGIN
-/
/-- `d` is an RSASSA-PSS-params value with these parameters, in the
encodings a verifier accepts: each of hashAlgorithm, maskGenAlgorithm and
trailerField absent when it has its default value or present (explicit
tags, RFC 4055 6), and saltLength absent exactly when it is 20, as DER
requires of a DEFAULT value (X.690 11.5, text not in rfc-audit/rfc). -/
def PssParams.Encodes (d : Node) (p : PssParams) : Prop :=
  p.hash.PssHash ∧ p.mgfHash.PssHash ∧
  ∃ hashField mgfField saltField trailerField : List Node,
    d = seqDer (hashField ++ mgfField ++ saltField ++ trailerField) ∧
    ((hashField = [] ∧ p.hash = .sha1) ∨
      ∃ id, hashField = [.cons (Tag.ctx 0) [id]] ∧ HashIdentifier id p.hash) ∧
    ((mgfField = [] ∧ p.mgfHash = .sha1) ∨
      ∃ id, mgfField = [.cons (Tag.ctx 1) [(AlgorithmIdentifier.mk oidMgf1 (some id)).der]] ∧
        HashIdentifier id p.mgfHash) ∧
    ((saltField = [] ∧ p.saltLength = 20) ∨
      (saltField = [.cons (Tag.ctx 2) [intDer p.saltLength]] ∧ p.saltLength ≠ 20)) ∧
    (trailerField = [] ∨ trailerField = [.cons (Tag.ctx 3) [intDer 1]])

/- RFC text (verbatim):
RFC 3279 2.2:
   Certificates and CRLs conforming to [RFC 3280] may be signed with any
   public key signature algorithm.  The certificate or CRL indicates the
   algorithm through an algorithm identifier which appears in the
   signatureAlgorithm field within the Certificate or CertificateList.
   This algorithm identifier is an OID and has optionally associated
   parameters.  This section identifies algorithm identifiers and
   parameters that MUST be used in the signatureAlgorithm field in a
   Certificate or CertificateList.

RFC 5280 4.1.1.2:
   The signatureAlgorithm field contains the identifier for the
   cryptographic algorithm used by the CA to sign this certificate.
   [RFC3279], [RFC4055], and [RFC4491] list supported signature
   algorithms, but other signature algorithms MAY also be supported.
-/
/-- The signature algorithms of RFC 3279, RFC 4055, RFC 5758 and RFC 8410. -/
inductive SignatureAlgorithm where
  /-- RSASSA-PKCS1-v1_5 with a hash (RFC 3279 2.2.1, RFC 4055 5). -/
  | rsaPkcs1 (hash : DigestAlgorithm)
  /-- RSASSA-PSS with its parameters (RFC 4055 3). -/
  | rsaPss (params : PssParams)
  /-- DSA with a hash (RFC 3279 2.2.2, RFC 5758 3.1). -/
  | dsa (hash : DigestAlgorithm)
  /-- ECDSA with a hash (RFC 3279 2.2.3, RFC 5758 3.2). -/
  | ecdsa (hash : DigestAlgorithm)
  /-- Ed25519 (RFC 8410 6). -/
  | ed25519
  /-- Ed448 (RFC 8410 6). -/
  | ed448
  deriving DecidableEq, Repr

/- No RFC rule: the identifier-to-algorithm relation; each constructor has its RFC text -/
/-- The algorithm identifier `a` names the signature algorithm `s`, with
the parameters its RFC requires. -/
inductive SignatureAlgorithm.Of : AlgorithmIdentifier → SignatureAlgorithm → Prop where
  /- RFC text (verbatim):
  RFC 3279 2.2.1:
     When any of these three OIDs appears within the ASN.1 type
     AlgorithmIdentifier, the parameters component of that type SHALL be
     the ASN.1 type NULL.
  -/
  | pkcs1Legacy (h : DigestAlgorithm) (legacy : h = .md2 ∨ h = .md5 ∨ h = .sha1) :
      SignatureAlgorithm.Of ⟨h.rsaOid, some nullDer⟩ (.rsaPkcs1 h)
  /- RFC text (verbatim):
  RFC 4055 5:
     When any of these four object identifiers appears within an
     AlgorithmIdentifier, the parameters MUST be NULL.  Implementations
     MUST accept the parameters being absent as well as present.
  -/
  | pkcs1Sha2 (h : DigestAlgorithm) (sha2 : h = .sha224 ∨ h = .sha256 ∨ h = .sha384 ∨ h = .sha512)
      (parameters : Option Node) (nullOrAbsent : parameters = some nullDer ∨ parameters = none) :
      SignatureAlgorithm.Of ⟨h.rsaOid, parameters⟩ (.rsaPkcs1 h)
  /- RFC text (verbatim):
  RFC 4055 3.1:
     When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
     MUST employ the RSASSA-PSS-params syntax.  The parameters may be
     either absent or present when used as subject public key information.
     The parameters MUST be present when used in the algorithm identifier
     associated with a signature value.
  -/
  | pss (p : PssParams) (d : Node) (encodes : p.Encodes d) :
      SignatureAlgorithm.Of ⟨oidRsassaPss, some d⟩ (.rsaPss p)
  /- RFC text (verbatim):
  RFC 3279 2.2.2:
     When the id-dsa-with-sha1 algorithm identifier appears as the
     algorithm field in an AlgorithmIdentifier, the encoding SHALL omit
     the parameters field.  That is, the AlgorithmIdentifier SHALL be a
     SEQUENCE of one component: the OBJECT IDENTIFIER id-dsa-with-sha1.

  RFC 5758 3.1:
     When the id-dsa-with-sha224 or id-dsa-with-sha256 algorithm
     identifier appears in the algorithm field as an AlgorithmIdentifier,
     the encoding SHALL omit the parameters field.  That is, the
     AlgorithmIdentifier SHALL be a SEQUENCE of one component, the OID id-
     dsa-with-sha224 or id-dsa-with-sha256.
  -/
  | dsa (h : DigestAlgorithm) (oid : Oid) (named : h.dsaOid = some oid) :
      SignatureAlgorithm.Of ⟨oid, none⟩ (.dsa h)
  /- RFC text (verbatim):
  RFC 3279 2.2.3:
     When the ecdsa-with-SHA1 algorithm identifier appears as the
     algorithm field in an AlgorithmIdentifier, the encoding MUST omit the
     parameters field.  That is, the AlgorithmIdentifier SHALL be a
     SEQUENCE of one component: the OBJECT IDENTIFIER ecdsa-with-SHA1.

  RFC 5758 3.2:
     When the ecdsa-with-SHA224, ecdsa-with-SHA256, ecdsa-with-SHA384, or
     ecdsa-with-SHA512 algorithm identifier appears in the algorithm field
     as an AlgorithmIdentifier, the encoding MUST omit the parameters
     field.  That is, the AlgorithmIdentifier SHALL be a SEQUENCE of one
     component, the OID ecdsa-with-SHA224, ecdsa-with-SHA256, ecdsa-with-
     SHA384, or ecdsa-with-SHA512.
  -/
  | ecdsa (h : DigestAlgorithm) (oid : Oid) (named : h.ecdsaOid = some oid) :
      SignatureAlgorithm.Of ⟨oid, none⟩ (.ecdsa h)
  /- RFC text (verbatim):
  RFC 8410 6:
     The same algorithm identifiers are used for signatures as are used
     for public keys.  When used to identify signature algorithms, the
     parameters MUST be absent.
  -/
  | ed25519 : SignatureAlgorithm.Of ⟨oidEd25519, none⟩ .ed25519
  /- RFC text (verbatim):
  RFC 8410 6:
     The same algorithm identifiers are used for signatures as are used
     for public keys.  When used to identify signature algorithms, the
     parameters MUST be absent.
  -/
  | ed448 : SignatureAlgorithm.Of ⟨oidEd448, none⟩ .ed448

/- RFC text (verbatim):
RFC 3279 2.2:
   This section identifies algorithm identifiers and
   parameters that MUST be used in the signatureAlgorithm field in a
   Certificate or CertificateList.
-/
/-- The object identifiers of the signature algorithms stated here. An
identifier with one of them and other parameters names none of them. -/
def SignatureOidKnown (o : Oid) : Prop :=
  (∃ h : DigestAlgorithm, o = h.rsaOid) ∨ o = oidRsassaPss ∨
    (∃ h : DigestAlgorithm, h.dsaOid = some o) ∨ (∃ h : DigestAlgorithm, h.ecdsaOid = some o) ∨
    o = oidEd25519 ∨ o = oidEd448

/-! ## Public keys -/

/- RFC text (verbatim):
RFC 5280 4.1.2.7:
   This field is used to carry the public key and identify the algorithm
   with which the key is used (e.g., RSA, DSA, or Diffie-Hellman).  The
   algorithm is identified using the AlgorithmIdentifier structure
   specified in Section 4.1.1.2.  The object identifiers for the
   supported algorithms and the methods for encoding the public key
   materials (public key and parameters) are specified in [RFC3279],
   [RFC4055], and [RFC4491].

RFC 8017 3.1:
   For the purposes of this document, an RSA public key consists of two
   components:

         n        the RSA modulus, a positive integer
         e        the RSA public exponent, a positive integer
-/
/-- The signature keys of RFC 3279, RFC 4055, RFC 5480 and RFC 8410. -/
inductive PublicKey where
  /-- rsaEncryption: the modulus n and the public exponent e. -/
  | rsa (n e : Nat)
  /-- id-RSASSA-PSS, with its RSASSA-PSS-params when present. -/
  | rsaPss (n e : Nat) (params : Option PssParams)
  /-- id-dsa: the public key y. -/
  | dsa (y : Nat)
  /-- id-ecPublicKey: the namedCurve and the ECPoint octets. -/
  | ec (curve : Oid) (point : Bytes)
  /-- id-Ed25519: the public key octets. -/
  | ed25519 (key : Bytes)
  /-- id-Ed448: the public key octets. -/
  | ed448 (key : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 3279 2.3.1:
   The RSA public key MUST be encoded using the ASN.1 type RSAPublicKey:

      RSAPublicKey ::= SEQUENCE {
         modulus            INTEGER,    -- n
         publicExponent     INTEGER  }  -- e

   where modulus is the modulus n, and publicExponent is the public
   exponent e.  The DER encoded RSAPublicKey is the value of the BIT
   STRING subjectPublicKey.

RFC 4055 1.2:
   Regardless of the object identifier used, the RSA public key is
   encoded in the same manner in the subject public key information.
   The RSA public key MUST be encoded using the type RSAPublicKey type:

      RSAPublicKey  ::=  SEQUENCE  {
         modulus            INTEGER,    -- n
         publicExponent     INTEGER  }  -- e

   Here, the modulus is the modulus n, and publicExponent is the public
   exponent e.  The DER encoded RSAPublicKey is carried in the
   subjectPublicKey BIT STRING within the subject public key
   information.
-/
/-- The subjectPublicKey of an RSA key (n, e). -/
def rsaPublicKeyBits (n e : Nat) : List Bool :=
  octetBits (seqDer [intDer n, intDer e]).encode

end X509Spec.Algorithms

end
