import Asn1Ber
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
| 5958 Appendix A; X.690 clauses 8, 10, 11 | ASN.1 tags, lengths, primitive contents, constructed strings, SET ordering and DEFAULT omission obey the selected BER/DER rules. | `Asn1Spec.NodeEncodes`, `Asn1Spec.Node.wf`, `Asn1Spec.Node.intrinsic`, `Asn1Spec.UniversalNode`, `Asn1Spec.OctetStr`, `Asn1Spec.BitStr`, `Asn1Spec.SetOfOrder` (rfc/asn1), `DefaultComp` |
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

The key formats this specification covers:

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
  OneAsymmetricKeyAttributes and PrivateKeyAlgorithms as open sets (its
  ASN.1 module marks both "For local profiles") and defines no attribute
  type; such values are kept as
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

/- States no RFC rule: octet strings. -/
abbrev Bytes := List UInt8

/-! ## 1–2. X.690

The encodings and the contents of the universal types are those of
`rfc/asn1` (`Asn1Spec`, files `Asn1ProtoSpec` and `Asn1Ber`): BER and DER
(`Rules`, `NodeEncodes`), INTEGER (`UIntNode`, `IntNode`), OBJECT
IDENTIFIER (`Oid`, `OidNode`), NULL (`NullNode`), OCTET STRING and BIT
STRING (`OctetStr`, `BitStr`), SET OF order (`SetOfOrder`), the character
strings (`CharacterContent`), and the rules of a universal tag inside an
open value (`Node.intrinsic`). This specification states no X.690 rule
of its own. -/

open Asn1Spec (Node Rules NodeEncodes Oid OidNode NullNode UIntNode IntNode OctetStr
  BitStr SetOfOrder CharacterContent DefaultComp bigEndian)

/- RFC text (verbatim):
RFC 5480 2.2:
  2.2.  Subject Public Key

     The subjectPublicKey from SubjectPublicKeyInfo is the ECC public key.
     ECC public keys have the following syntax:

       ECPoint ::= OCTET STRING

     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.  The hybrid form of the ECC
     public key from [X9.62] MUST NOT be used.  As specified in [SEC1]:

        o The elliptic curve public key (a value of type ECPoint that is
          an OCTET STRING) is mapped to a subjectPublicKey (a value of
          type BIT STRING) as follows: the most significant bit of the
          OCTET STRING value becomes the most significant bit of the BIT
          STRING value, and so on; the least significant bit of the OCTET
          STRING becomes the least significant bit of the BIT STRING.
          Conversion routines are found in Sections 2.3.1 and 2.3.2 of
          [SEC1].

        o The first octet of the OCTET STRING indicates whether the key is
          compressed or uncompressed.  The uncompressed form is indicated
          by 0x04 and the compressed form is indicated by either 0x02 or
          0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
          any other value is included in the first octet.
-/
/-- Bits to octets, eight at a time, the first bit as the most significant
(RFC 5480 Section 2.2: "the most significant bit of the OCTET STRING value
becomes the most significant bit of the BIT STRING value"). Only applied to
bit strings whose length is a multiple of 8. -/
def bitsToBytes : List Bool → Bytes
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      ([b0, b1, b2, b3, b4, b5, b6, b7].foldl (fun (acc : Nat) (b : Bool) => acc * 2 + (if b = true then 1 else 0)) 0).toUInt8
        :: bitsToBytes rest
  | _ => []

/-! ## 3. ASN.1 structures, as parsed from TLV trees

Each `...Node` relation says exactly which trees are a value of the type and
which value they carry. Tags follow the modules: RFC 5958 Appendix A is
`DEFINITIONS IMPLICIT TAGS`, so `[0] Attributes` is a constructed `[0]` whose
contents are the SET OF components, and `[1] PublicKey` is a BIT STRING
encoding with tag `[1]` (the RFC 8410 Section 10.3 example shows `81 21 00
...`). RFC 5915 Appendix A is `DEFINITIONS EXPLICIT TAGS` (module
`id-mod-ecprivateKey(65)`, importing ECParameters and NamedCurve from
RFC 5912 PKIXAlgs-2009), so `[0]` and `[1]` in ECPrivateKey wrap a complete
inner encoding. -/

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
/-- RFC 5911 (`Attribute{}` imported by RFC 5958 Appendix A):
`SEQUENCE { attrType OBJECT IDENTIFIER, attrValues SET OF ... }`. The values
are open types, kept as their TLV trees. -/
structure Attribute where
  attrType : Oid
  values : List Node

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
def AttributeTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Node) (a : Attribute) : Prop :=
  ∃ ot, t = .cons ⟨.universal, 16⟩ [ot, .cons ⟨.universal, 17⟩ a.values] ∧
    OidNode ot a.attrType ∧ SetOfOrder r a.values ∧ Node.intrinsicList r reg a.values

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
/-- RFC 5958 Section 2: `attributes [0] Attributes OPTIONAL` with
`Attributes ::= SET OF Attribute`, implicitly tagged. -/
def AttributesTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Node)
    (as : List Attribute) : Prop :=
  ∃ ts, t = .cons ⟨.contextSpecific, 0⟩ ts ∧ List.Forall₂ (AttributeTlv r reg) ts as ∧ SetOfOrder r ts

/- RFC text (verbatim):
RFC 8410 3:
  3.  Curve25519 and Curve448 Algorithm Identifiers

     Certificates conforming to [RFC5280] can convey a public key for any
     public key algorithm.  The certificate indicates the algorithm
     through an algorithm identifier.  An algorithm identifier consists of
     an OID and optional parameters.

     The AlgorithmIdentifier type, which is included for convenience, is
     defined as follows:

     AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm   OBJECT IDENTIFIER,
         parameters  ANY DEFINED BY algorithm OPTIONAL
     }

     The fields in AlgorithmIdentifier have the following meanings:

     o  algorithm identifies the cryptographic algorithm with an object
        identifier.  Four such OIDs are defined below.

     o  parameters, which are optional, are the associated parameters for
        the algorithm identifier in the algorithm field.

     In this document, we define four new OIDs for identifying the
     different curve/algorithm pairs: the curves being curve25519 and
     curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
     all of the OIDs, the parameters MUST be absent.

     It is possible to find systems that require the parameters to be
     present.  This can be due to either a defect in the original 1997
     syntax or a programming error where developers never got input where
     this was not true.  The optimal solution is to fix these systems;
     where this is not possible, the problem needs to be restricted to
     that subsystem and not propagated to the Internet.

     The same algorithm identifiers are used for identifying a public key,
     a private key, and a signature (for the two EdDSA related OIDs).
     Additional encoding information is provided below for each of these
     locations.

     id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
     id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
     id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
     id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- AlgorithmIdentifier (RFC 8410 Section 3, RFC 5958 Appendix A via
RFC 5912): `SEQUENCE { algorithm OBJECT IDENTIFIER, parameters ANY DEFINED
BY algorithm OPTIONAL }`. -/
structure AlgId where
  algorithm : Oid
  parameters : Option Node

/- RFC text (verbatim):
RFC 5280 4.1.1.2:
  4.1.1.2.  signatureAlgorithm

     The signatureAlgorithm field contains the identifier for the
     cryptographic algorithm used by the CA to sign this certificate.
     [RFC3279], [RFC4055], and [RFC4491] list supported signature
     algorithms, but other signature algorithms MAY also be supported.

     An algorithm identifier is defined by the following ASN.1 structure:

     AlgorithmIdentifier  ::=  SEQUENCE  {
          algorithm               OBJECT IDENTIFIER,
          parameters              ANY DEFINED BY algorithm OPTIONAL  }

     The algorithm identifier is used to identify a cryptographic
     algorithm.  The OBJECT IDENTIFIER component identifies the algorithm
     (such as DSA with SHA-1).  The contents of the optional parameters
     field will vary according to the algorithm identified.

     This field MUST contain the same algorithm identifier as the
     signature field in the sequence tbsCertificate (Section 4.1.2.3).
-/
def AlgIdTlv (t : Node) (a : AlgId) : Prop :=
  ∃ ot rest, t = .cons ⟨.universal, 16⟩ (ot :: rest) ∧ OidNode ot a.algorithm ∧
    ((rest = [] ∧ a.parameters = none) ∨ (∃ p, rest = [p] ∧ a.parameters = some p))

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 5208 5:
  5.  Private-Key Information Syntax

     This section gives the syntax for private-key information.

     Private-key information shall have ASN.1 type PrivateKeyInfo:

        PrivateKeyInfo ::= SEQUENCE {
          version                   Version,
          privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
          privateKey                PrivateKey,
          attributes           [0]  IMPLICIT Attributes OPTIONAL }

        Version ::= INTEGER

        PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier

        PrivateKey ::= OCTET STRING

        Attributes ::= SET OF Attribute

     The fields of type PrivateKeyInfo have the following meanings:

        version is the syntax version number, for compatibility with
        future revisions of this document.  It shall be 0 for this version
        of the document.

        privateKeyAlgorithm identifies the private-key algorithm.  One
        example of a private-key algorithm is PKCS #1's rsaEncryption
        [PKCS#1].

        privateKey is an octet string whose contents are the value of the
        private key.  The interpretation of the contents is defined in the
        registration of the private-key algorithm.  For an RSA private
        key, for example, the contents are a BER encoding of a value of
        type RSAPrivateKey.

        attributes is a set of attributes.  These are the extended
        information that is encrypted along with the private-key
        information.

X.680 52.1:
  52.1     The extension marker, ellipsis, is an indication that extension additions are expected. It makes no statement as
  to how such additions should be handled other than that they shall not be treated as an error during the decoding
  process.
-/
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
  extensions : List Node

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
def OakTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Node) (k : RawOak) : Prop :=
  ∃ vt at_ pt rest, t = .cons ⟨.universal, 16⟩ (vt :: at_ :: pt :: rest) ∧
    UIntNode vt k.version ∧ AlgIdTlv at_ k.privateKeyAlgorithm ∧ at_.intrinsic r reg ∧
    OctetStr r .universal 4 pt k.privateKey ∧
    ∃ attrPart pubPart, rest = attrPart ++ pubPart ++ k.extensions ∧
      (match k.attributes with
        | none => attrPart = []
        | some as => ∃ x, attrPart = [x] ∧ AttributesTlv r reg x as) ∧
      (match k.publicKey with
        | none => pubPart = []
        | some bits => ∃ x, pubPart = [x] ∧ BitStr r .contextSpecific 1 x bits) ∧
      (∀ x ∈ k.extensions, ¬ x.HasTag .contextSpecific 0 ∧ ¬ x.HasTag .contextSpecific 1 ∧ x.intrinsic r reg)

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
/-- RFC 5958 Section 2: `AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF
OneAsymmetricKey`. The size bound is the rule `.emptyPackage`. -/
def PackageTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Node)
    (ks : List RawOak) : Prop :=
  ∃ ts, t = .cons ⟨.universal, 16⟩ ts ∧ List.Forall₂ (OakTlv r reg) ts ks

/- RFC text (verbatim):
RFC 5208 6:
  6.  Encrypted Private-Key Information Syntax

     This section gives the syntax for encrypted private-key information.

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

        EncryptedPrivateKeyInfo ::= SEQUENCE {
          encryptionAlgorithm  EncryptionAlgorithmIdentifier,
          encryptedData        EncryptedData }

        EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier

        EncryptedData ::= OCTET STRING

     The fields of type EncryptedPrivateKeyInfo have the following
     meanings:

        encryptionAlgorithm identifies the algorithm under which the
        private-key information is encrypted.  Two examples are PKCS #5's
        pbeWithMD2AndDES-CBC and pbeWithMD5AndDES-CBC [PKCS#5].

        encryptedData is the result of encrypting the private-key
        information.

     The encryption process involves the following two steps:

        1. The private-key information is BER encoded, yielding an octet
           string.

        2. The result of step 1 is encrypted with the secret key to give
           an octet string, the result of the encryption process.

RFC 5958 3:
  3.  Encrypted Private Key Info

     This section gives the syntax for encrypted private-key information,
     which is used by [P12].

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

       EncryptedPrivateKeyInfo ::= SEQUENCE {
         encryptionAlgorithm  EncryptionAlgorithmIdentifier,
         encryptedData        EncryptedData }

       EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { CONTENT-ENCRYPTION,
                                            { KeyEncryptionAlgorithms } }

       EncryptedData ::= OCTET STRING

     The fields in EncryptedPrivateKeyInfo are used as follows:

     - encryptionAlgorithm identifies the algorithm under which the
       private-key information is encrypted.

     - encryptedData is the result of encrypting the private-key
       information  (i.e., the PrivateKeyInfo).

     The encryption process involves the following two steps:

     1. The private-key information is encoded, yielding an octet string.
        Generators SHOULD use DER [X.690] and receivers MUST support BER
        [X.690], which also includes DER [X.690].

     2. The result of step 1 is encrypted with the secret key to give an
        octet string, the result of the encryption process.
-/
/-- EncryptedPrivateKeyInfo (RFC 5208 Section 6, RFC 5958 Section 3):
`SEQUENCE { encryptionAlgorithm AlgorithmIdentifier, encryptedData OCTET
STRING }`. -/
structure EncryptedPrivateKeyInfo where
  encryptionAlgorithm : AlgId
  encryptedData : Bytes

/- RFC text (verbatim):
RFC 5958 3:
  3.  Encrypted Private Key Info

     This section gives the syntax for encrypted private-key information,
     which is used by [P12].

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

       EncryptedPrivateKeyInfo ::= SEQUENCE {
         encryptionAlgorithm  EncryptionAlgorithmIdentifier,
         encryptedData        EncryptedData }

       EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { CONTENT-ENCRYPTION,
                                            { KeyEncryptionAlgorithms } }

       EncryptedData ::= OCTET STRING

     The fields in EncryptedPrivateKeyInfo are used as follows:

     - encryptionAlgorithm identifies the algorithm under which the
       private-key information is encrypted.

     - encryptedData is the result of encrypting the private-key
       information  (i.e., the PrivateKeyInfo).

     The encryption process involves the following two steps:

     1. The private-key information is encoded, yielding an octet string.
        Generators SHOULD use DER [X.690] and receivers MUST support BER
        [X.690], which also includes DER [X.690].

     2. The result of step 1 is encrypted with the secret key to give an
        octet string, the result of the encryption process.
-/
def EpkiTlv (r : Rules) (reg : Charsets.Iso2022.Register) (t : Node)
    (v : EncryptedPrivateKeyInfo) : Prop :=
  ∃ at_ dt, t = .cons ⟨.universal, 16⟩ [at_, dt] ∧ AlgIdTlv at_ v.encryptionAlgorithm ∧
    at_.intrinsic r reg ∧ OctetStr r .universal 4 dt v.encryptedData

/- RFC text (verbatim):
RFC 8017 A.1.2:
  A.1.2.  RSA Private Key Syntax

     An RSA private key should be represented with the ASN.1 type
     RSAPrivateKey:

           RSAPrivateKey ::= SEQUENCE {
               version           Version,
               modulus           INTEGER,  -- n
               publicExponent    INTEGER,  -- e
               privateExponent   INTEGER,  -- d
               prime1            INTEGER,  -- p
               prime2            INTEGER,  -- q
               exponent1         INTEGER,  -- d mod (p-1)
               exponent2         INTEGER,  -- d mod (q-1)
               coefficient       INTEGER,  -- (inverse of q) mod p
               otherPrimeInfos   OtherPrimeInfos OPTIONAL
           }

     The fields of type RSAPrivateKey have the following meanings:

     o  version is the version number, for compatibility with future
        revisions of this document.  It SHALL be 0 for this version of the
        document, unless multi-prime is used; in which case, it SHALL be
        1.

              Version ::= INTEGER { two-prime(0), multi(1) }
                 (CONSTRAINED BY
                 {-- version must be multi if otherPrimeInfos present --})

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.

     o  privateExponent is the RSA private exponent d.

     o  prime1 is the prime factor p of n.

     o  prime2 is the prime factor q of n.

     o  exponent1 is d mod (p - 1).

     o  exponent2 is d mod (q - 1).

     o  coefficient is the CRT coefficient q^(-1) mod p.

     o  otherPrimeInfos contains the information for the additional primes
        r_3, ..., r_u, in order.  It SHALL be omitted if version is 0 and
        SHALL contain at least one instance of OtherPrimeInfo if version
        is 1.

              OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo

              OtherPrimeInfo ::= SEQUENCE {
                  prime             INTEGER,  -- ri
                  exponent          INTEGER,  -- di
                  coefficient       INTEGER   -- ti
              }

     The fields of type OtherPrimeInfo have the following meanings:

     o  prime is a prime factor r_i of n, where i >= 3.

     o  exponent is d_i = d mod (r_i - 1).

     o  coefficient is the CRT coefficient t_i = (r_1 * r_2 * ... *
        r_(i-1))^(-1) mod r_i.

     Note: It is important to protect the RSA private key against both
     disclosure and modification.  Techniques for such protection are
     outside the scope of this document.  Methods for storing and
     distributing private keys and other cryptographic data are described
     in PKCS #12 and #15.
-/
/-- RFC 8017 A.1.2: `OtherPrimeInfo ::= SEQUENCE { prime, exponent,
coefficient }`, all INTEGER. -/
structure OtherPrimeInfo where
  prime : Int
  exponent : Int
  coefficient : Int

/- RFC text (verbatim):
RFC 8017 A.1.2:
  A.1.2.  RSA Private Key Syntax

     An RSA private key should be represented with the ASN.1 type
     RSAPrivateKey:

           RSAPrivateKey ::= SEQUENCE {
               version           Version,
               modulus           INTEGER,  -- n
               publicExponent    INTEGER,  -- e
               privateExponent   INTEGER,  -- d
               prime1            INTEGER,  -- p
               prime2            INTEGER,  -- q
               exponent1         INTEGER,  -- d mod (p-1)
               exponent2         INTEGER,  -- d mod (q-1)
               coefficient       INTEGER,  -- (inverse of q) mod p
               otherPrimeInfos   OtherPrimeInfos OPTIONAL
           }

     The fields of type RSAPrivateKey have the following meanings:

     o  version is the version number, for compatibility with future
        revisions of this document.  It SHALL be 0 for this version of the
        document, unless multi-prime is used; in which case, it SHALL be
        1.

              Version ::= INTEGER { two-prime(0), multi(1) }
                 (CONSTRAINED BY
                 {-- version must be multi if otherPrimeInfos present --})

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.

     o  privateExponent is the RSA private exponent d.

     o  prime1 is the prime factor p of n.

     o  prime2 is the prime factor q of n.

     o  exponent1 is d mod (p - 1).

     o  exponent2 is d mod (q - 1).

     o  coefficient is the CRT coefficient q^(-1) mod p.

     o  otherPrimeInfos contains the information for the additional primes
        r_3, ..., r_u, in order.  It SHALL be omitted if version is 0 and
        SHALL contain at least one instance of OtherPrimeInfo if version
        is 1.

              OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo

              OtherPrimeInfo ::= SEQUENCE {
                  prime             INTEGER,  -- ri
                  exponent          INTEGER,  -- di
                  coefficient       INTEGER   -- ti
              }

     The fields of type OtherPrimeInfo have the following meanings:

     o  prime is a prime factor r_i of n, where i >= 3.

     o  exponent is d_i = d mod (r_i - 1).

     o  coefficient is the CRT coefficient t_i = (r_1 * r_2 * ... *
        r_(i-1))^(-1) mod r_i.

     Note: It is important to protect the RSA private key against both
     disclosure and modification.  Techniques for such protection are
     outside the scope of this document.  Methods for storing and
     distributing private keys and other cryptographic data are described
     in PKCS #12 and #15.
-/
def OtherPrimeTlv (t : Node) (o : OtherPrimeInfo) : Prop :=
  ∃ a b c, t = .cons ⟨.universal, 16⟩ [a, b, c] ∧ UIntNode a o.prime ∧ UIntNode b o.exponent ∧
    UIntNode c o.coefficient

/- RFC text (verbatim):
RFC 8017 A.1.2:
  A.1.2.  RSA Private Key Syntax

     An RSA private key should be represented with the ASN.1 type
     RSAPrivateKey:

           RSAPrivateKey ::= SEQUENCE {
               version           Version,
               modulus           INTEGER,  -- n
               publicExponent    INTEGER,  -- e
               privateExponent   INTEGER,  -- d
               prime1            INTEGER,  -- p
               prime2            INTEGER,  -- q
               exponent1         INTEGER,  -- d mod (p-1)
               exponent2         INTEGER,  -- d mod (q-1)
               coefficient       INTEGER,  -- (inverse of q) mod p
               otherPrimeInfos   OtherPrimeInfos OPTIONAL
           }

     The fields of type RSAPrivateKey have the following meanings:

     o  version is the version number, for compatibility with future
        revisions of this document.  It SHALL be 0 for this version of the
        document, unless multi-prime is used; in which case, it SHALL be
        1.

              Version ::= INTEGER { two-prime(0), multi(1) }
                 (CONSTRAINED BY
                 {-- version must be multi if otherPrimeInfos present --})

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.

     o  privateExponent is the RSA private exponent d.

     o  prime1 is the prime factor p of n.

     o  prime2 is the prime factor q of n.

     o  exponent1 is d mod (p - 1).

     o  exponent2 is d mod (q - 1).

     o  coefficient is the CRT coefficient q^(-1) mod p.

     o  otherPrimeInfos contains the information for the additional primes
        r_3, ..., r_u, in order.  It SHALL be omitted if version is 0 and
        SHALL contain at least one instance of OtherPrimeInfo if version
        is 1.

              OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo

              OtherPrimeInfo ::= SEQUENCE {
                  prime             INTEGER,  -- ri
                  exponent          INTEGER,  -- di
                  coefficient       INTEGER   -- ti
              }

     The fields of type OtherPrimeInfo have the following meanings:

     o  prime is a prime factor r_i of n, where i >= 3.

     o  exponent is d_i = d mod (r_i - 1).

     o  coefficient is the CRT coefficient t_i = (r_1 * r_2 * ... *
        r_(i-1))^(-1) mod r_i.

     Note: It is important to protect the RSA private key against both
     disclosure and modification.  Techniques for such protection are
     outside the scope of this document.  Methods for storing and
     distributing private keys and other cryptographic data are described
     in PKCS #12 and #15.
-/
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

/- RFC text (verbatim):
RFC 8017 A.1.2:
  A.1.2.  RSA Private Key Syntax

     An RSA private key should be represented with the ASN.1 type
     RSAPrivateKey:

           RSAPrivateKey ::= SEQUENCE {
               version           Version,
               modulus           INTEGER,  -- n
               publicExponent    INTEGER,  -- e
               privateExponent   INTEGER,  -- d
               prime1            INTEGER,  -- p
               prime2            INTEGER,  -- q
               exponent1         INTEGER,  -- d mod (p-1)
               exponent2         INTEGER,  -- d mod (q-1)
               coefficient       INTEGER,  -- (inverse of q) mod p
               otherPrimeInfos   OtherPrimeInfos OPTIONAL
           }

     The fields of type RSAPrivateKey have the following meanings:

     o  version is the version number, for compatibility with future
        revisions of this document.  It SHALL be 0 for this version of the
        document, unless multi-prime is used; in which case, it SHALL be
        1.

              Version ::= INTEGER { two-prime(0), multi(1) }
                 (CONSTRAINED BY
                 {-- version must be multi if otherPrimeInfos present --})

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.

     o  privateExponent is the RSA private exponent d.

     o  prime1 is the prime factor p of n.

     o  prime2 is the prime factor q of n.

     o  exponent1 is d mod (p - 1).

     o  exponent2 is d mod (q - 1).

     o  coefficient is the CRT coefficient q^(-1) mod p.

     o  otherPrimeInfos contains the information for the additional primes
        r_3, ..., r_u, in order.  It SHALL be omitted if version is 0 and
        SHALL contain at least one instance of OtherPrimeInfo if version
        is 1.

              OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo

              OtherPrimeInfo ::= SEQUENCE {
                  prime             INTEGER,  -- ri
                  exponent          INTEGER,  -- di
                  coefficient       INTEGER   -- ti
              }

     The fields of type OtherPrimeInfo have the following meanings:

     o  prime is a prime factor r_i of n, where i >= 3.

     o  exponent is d_i = d mod (r_i - 1).

     o  coefficient is the CRT coefficient t_i = (r_1 * r_2 * ... *
        r_(i-1))^(-1) mod r_i.

     Note: It is important to protect the RSA private key against both
     disclosure and modification.  Techniques for such protection are
     outside the scope of this document.  Methods for storing and
     distributing private keys and other cryptographic data are described
     in PKCS #12 and #15.
-/
def RsaPrivateKeyTlv (t : Node) (k : RsaPrivateKey) : Prop :=
  ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 rest,
    t = .cons ⟨.universal, 16⟩ ([a0, a1, a2, a3, a4, a5, a6, a7, a8] ++ rest) ∧
    UIntNode a0 k.version ∧ UIntNode a1 k.modulus ∧ UIntNode a2 k.publicExponent ∧
    UIntNode a3 k.privateExponent ∧ UIntNode a4 k.prime1 ∧ UIntNode a5 k.prime2 ∧
    UIntNode a6 k.exponent1 ∧ UIntNode a7 k.exponent2 ∧ UIntNode a8 k.coefficient ∧
    (match k.otherPrimeInfos with
      | none => rest = []
      | some os => ∃ ys, rest = [.cons ⟨.universal, 16⟩ ys] ∧ List.Forall₂ OtherPrimeTlv ys os)

/- RFC text (verbatim):
RFC 8017 A.1.1:
  A.1.1.  RSA Public Key Syntax

     An RSA public key should be represented with the ASN.1 type
     RSAPublicKey:

           RSAPublicKey ::= SEQUENCE {
               modulus           INTEGER,  -- n
               publicExponent    INTEGER   -- e
           }

     The fields of type RSAPublicKey have the following meanings:

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.
-/
/-- RFC 8017 A.1.1: `RSAPublicKey ::= SEQUENCE { modulus INTEGER,
publicExponent INTEGER }`. -/
structure RsaPublicKey where
  modulus : Int
  publicExponent : Int
  deriving DecidableEq

/- RFC text (verbatim):
RFC 8017 A.1.1:
  A.1.1.  RSA Public Key Syntax

     An RSA public key should be represented with the ASN.1 type
     RSAPublicKey:

           RSAPublicKey ::= SEQUENCE {
               modulus           INTEGER,  -- n
               publicExponent    INTEGER   -- e
           }

     The fields of type RSAPublicKey have the following meanings:

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.
-/
def RsaPublicKeyTlv (t : Node) (k : RsaPublicKey) : Prop :=
  ∃ a b, t = .cons ⟨.universal, 16⟩ [a, b] ∧ UIntNode a k.modulus ∧ UIntNode b k.publicExponent

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
/-- RFC 5915 Section 3: ECPrivateKey. `parameters` holds the ECParameters
value inside `[0]`, `publicKey` the BIT STRING value inside `[1]`. -/
structure EcPrivateKey where
  version : Int
  privateKey : Bytes
  parameters : Option Node
  publicKey : Option (List Bool)

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
def EcPrivateKeyTlv (r : Rules) (t : Node) (k : EcPrivateKey) : Prop :=
  ∃ vt pt rest, t = .cons ⟨.universal, 16⟩ (vt :: pt :: rest) ∧ UIntNode vt k.version ∧
    OctetStr r .universal 4 pt k.privateKey ∧
    ∃ a b, rest = a ++ b ∧
      (match k.parameters with
        | none => a = []
        | some p => a = [.cons ⟨.contextSpecific, 0⟩ [p]]) ∧
      (match k.publicKey with
        | none => b = []
        | some bits => ∃ x, b = [.cons ⟨.contextSpecific, 1⟩ [x]] ∧ BitStr r .universal 3 x bits)

/-! ## 4. Algorithms and curves -/

/- RFC text (verbatim):
RFC 8017 A.1:
  A.1.  RSA Key Representation

     This section defines ASN.1 object identifiers for RSA public and
     private keys and defines the types RSAPublicKey and RSAPrivateKey.
     The intended application of these definitions includes X.509
     certificates, PKCS #8 [RFC5958], and PKCS #12 [RFC7292].

     The object identifier rsaEncryption identifies RSA public and private
     keys as defined in Appendices A.1.1 and A.1.2.  The parameters field
     has associated with this OID in a value of type AlgorithmIdentifier
     SHALL have a value of type NULL.

        rsaEncryption    OBJECT IDENTIFIER ::= { pkcs-1 1 }

     The definitions in this section have been extended to support multi-
     prime RSA, but they are backward compatible with previous versions.
-/
/-- RFC 8017 A.1: `rsaEncryption ::= { pkcs-1 1 }`, 1.2.840.113549.1.1.1. -/
def oidRsaEncryption : Oid := ⟨[1, 2, 840, 113549, 1, 1, 1]⟩
/- RFC text (verbatim):
RFC 5480 2.1.1:
  2.1.1.  Unrestricted Algorithm Identifier and Parameters

     The "unrestricted" algorithm identifier is:

       id-ecPublicKey OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

     The public key (ECPoint) syntax is described in Section 2.2.

     The parameter for id-ecPublicKey is as follows and MUST always be
     present:

       ECParameters ::= CHOICE {
         namedCurve         OBJECT IDENTIFIER
         -- implicitCurve   NULL
         -- specifiedCurve  SpecifiedECDomain
       }
         -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
         -- Details for SpecifiedECDomain can be found in [X9.62].
         -- Any future additions to this CHOICE should be coordinated
         -- with ANSI X9.

     The fields in ECParameters have the following meanings:

        o namedCurve identifies all the required values for a particular
          set of elliptic curve domain parameters to be represented by an
          object identifier.  This choice MUST be supported.  See Section
          2.1.1.1.

        o implicitCurve allows the elliptic curve domain parameters to be
          inherited.  This choice MUST NOT be used.

        o specifiedCurve, which is of type SpecifiedECDomain type (defined
          in [X9.62]), allows all of the elliptic curve domain parameters
          to be explicitly specified.  This choice MUST NOT be used.  See
          Section 5, "ASN.1 Considerations".

     The addition of any new choices in ECParameters needs to be
     coordinated with ANSI X9.

     The AlgorithmIdentifier within SubjectPublicKeyInfo is the only place
     within a certificate where the elliptic curve domain parameters may
     be located.  If the elliptic curve domain parameters are not present,
     then clients MUST reject the certificate.
-/
/-- RFC 5480 Section 2.1.1: id-ecPublicKey, 1.2.840.10045.2.1. -/
def oidEcPublicKey : Oid := ⟨[1, 2, 840, 10045, 2, 1]⟩
/- RFC text (verbatim):
RFC 5480 2.1.2:
  2.1.2.  Restricted Algorithm Identifiers and Parameters

     Two "restricted" algorithms are defined for key agreement algorithms:
     the Elliptic Curve Diffie-Hellman (ECDH) key agreement family schemes
     and the Elliptic Curve Menezes-Qu-Vanstone (ECMQV) key agreement
     family schemes.  Both algorithms are identified by an object
     identifier and have parameters.  The object identifier varies based
     on the algorithm, but the parameters are always ECParameters and they
     MUST always be present (see Section 2.1.1).

     The ECDH algorithm uses the following object identifier:

       id-ecDH OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) schemes(1)
         ecdh(12) }

     The ECMQV algorithm uses the following object identifier:

       id-ecMQV OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) schemes(1)
         ecmqv(13) }
-/
/-- RFC 5480 Section 2.1.2: id-ecDH, 1.3.132.1.12. -/
def oidEcDH : Oid := ⟨[1, 3, 132, 1, 12]⟩
/- RFC text (verbatim):
RFC 5480 2.1.2:
  2.1.2.  Restricted Algorithm Identifiers and Parameters

     Two "restricted" algorithms are defined for key agreement algorithms:
     the Elliptic Curve Diffie-Hellman (ECDH) key agreement family schemes
     and the Elliptic Curve Menezes-Qu-Vanstone (ECMQV) key agreement
     family schemes.  Both algorithms are identified by an object
     identifier and have parameters.  The object identifier varies based
     on the algorithm, but the parameters are always ECParameters and they
     MUST always be present (see Section 2.1.1).

     The ECDH algorithm uses the following object identifier:

       id-ecDH OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) schemes(1)
         ecdh(12) }

     The ECMQV algorithm uses the following object identifier:

       id-ecMQV OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) schemes(1)
         ecmqv(13) }
-/
/-- RFC 5480 Section 2.1.2: id-ecMQV, 1.3.132.1.13. -/
def oidEcMQV : Oid := ⟨[1, 3, 132, 1, 13]⟩
/- RFC text (verbatim):
RFC 8410 3:
  3.  Curve25519 and Curve448 Algorithm Identifiers

     Certificates conforming to [RFC5280] can convey a public key for any
     public key algorithm.  The certificate indicates the algorithm
     through an algorithm identifier.  An algorithm identifier consists of
     an OID and optional parameters.

     The AlgorithmIdentifier type, which is included for convenience, is
     defined as follows:

     AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm   OBJECT IDENTIFIER,
         parameters  ANY DEFINED BY algorithm OPTIONAL
     }

     The fields in AlgorithmIdentifier have the following meanings:

     o  algorithm identifies the cryptographic algorithm with an object
        identifier.  Four such OIDs are defined below.

     o  parameters, which are optional, are the associated parameters for
        the algorithm identifier in the algorithm field.

     In this document, we define four new OIDs for identifying the
     different curve/algorithm pairs: the curves being curve25519 and
     curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
     all of the OIDs, the parameters MUST be absent.

     It is possible to find systems that require the parameters to be
     present.  This can be due to either a defect in the original 1997
     syntax or a programming error where developers never got input where
     this was not true.  The optimal solution is to fix these systems;
     where this is not possible, the problem needs to be restricted to
     that subsystem and not propagated to the Internet.

     The same algorithm identifiers are used for identifying a public key,
     a private key, and a signature (for the two EdDSA related OIDs).
     Additional encoding information is provided below for each of these
     locations.

     id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
     id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
     id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
     id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- RFC 8410 Section 3: id-X25519, 1.3.101.110. -/
def oidX25519 : Oid := ⟨[1, 3, 101, 110]⟩
/- RFC text (verbatim):
RFC 8410 3:
  3.  Curve25519 and Curve448 Algorithm Identifiers

     Certificates conforming to [RFC5280] can convey a public key for any
     public key algorithm.  The certificate indicates the algorithm
     through an algorithm identifier.  An algorithm identifier consists of
     an OID and optional parameters.

     The AlgorithmIdentifier type, which is included for convenience, is
     defined as follows:

     AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm   OBJECT IDENTIFIER,
         parameters  ANY DEFINED BY algorithm OPTIONAL
     }

     The fields in AlgorithmIdentifier have the following meanings:

     o  algorithm identifies the cryptographic algorithm with an object
        identifier.  Four such OIDs are defined below.

     o  parameters, which are optional, are the associated parameters for
        the algorithm identifier in the algorithm field.

     In this document, we define four new OIDs for identifying the
     different curve/algorithm pairs: the curves being curve25519 and
     curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
     all of the OIDs, the parameters MUST be absent.

     It is possible to find systems that require the parameters to be
     present.  This can be due to either a defect in the original 1997
     syntax or a programming error where developers never got input where
     this was not true.  The optimal solution is to fix these systems;
     where this is not possible, the problem needs to be restricted to
     that subsystem and not propagated to the Internet.

     The same algorithm identifiers are used for identifying a public key,
     a private key, and a signature (for the two EdDSA related OIDs).
     Additional encoding information is provided below for each of these
     locations.

     id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
     id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
     id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
     id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- RFC 8410 Section 3: id-X448, 1.3.101.111. -/
def oidX448 : Oid := ⟨[1, 3, 101, 111]⟩
/- RFC text (verbatim):
RFC 8410 3:
  3.  Curve25519 and Curve448 Algorithm Identifiers

     Certificates conforming to [RFC5280] can convey a public key for any
     public key algorithm.  The certificate indicates the algorithm
     through an algorithm identifier.  An algorithm identifier consists of
     an OID and optional parameters.

     The AlgorithmIdentifier type, which is included for convenience, is
     defined as follows:

     AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm   OBJECT IDENTIFIER,
         parameters  ANY DEFINED BY algorithm OPTIONAL
     }

     The fields in AlgorithmIdentifier have the following meanings:

     o  algorithm identifies the cryptographic algorithm with an object
        identifier.  Four such OIDs are defined below.

     o  parameters, which are optional, are the associated parameters for
        the algorithm identifier in the algorithm field.

     In this document, we define four new OIDs for identifying the
     different curve/algorithm pairs: the curves being curve25519 and
     curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
     all of the OIDs, the parameters MUST be absent.

     It is possible to find systems that require the parameters to be
     present.  This can be due to either a defect in the original 1997
     syntax or a programming error where developers never got input where
     this was not true.  The optimal solution is to fix these systems;
     where this is not possible, the problem needs to be restricted to
     that subsystem and not propagated to the Internet.

     The same algorithm identifiers are used for identifying a public key,
     a private key, and a signature (for the two EdDSA related OIDs).
     Additional encoding information is provided below for each of these
     locations.

     id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
     id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
     id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
     id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- RFC 8410 Section 3: id-Ed25519, 1.3.101.112. -/
def oidEd25519 : Oid := ⟨[1, 3, 101, 112]⟩
/- RFC text (verbatim):
RFC 8410 3:
  3.  Curve25519 and Curve448 Algorithm Identifiers

     Certificates conforming to [RFC5280] can convey a public key for any
     public key algorithm.  The certificate indicates the algorithm
     through an algorithm identifier.  An algorithm identifier consists of
     an OID and optional parameters.

     The AlgorithmIdentifier type, which is included for convenience, is
     defined as follows:

     AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm   OBJECT IDENTIFIER,
         parameters  ANY DEFINED BY algorithm OPTIONAL
     }

     The fields in AlgorithmIdentifier have the following meanings:

     o  algorithm identifies the cryptographic algorithm with an object
        identifier.  Four such OIDs are defined below.

     o  parameters, which are optional, are the associated parameters for
        the algorithm identifier in the algorithm field.

     In this document, we define four new OIDs for identifying the
     different curve/algorithm pairs: the curves being curve25519 and
     curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
     all of the OIDs, the parameters MUST be absent.

     It is possible to find systems that require the parameters to be
     present.  This can be due to either a defect in the original 1997
     syntax or a programming error where developers never got input where
     this was not true.  The optimal solution is to fix these systems;
     where this is not possible, the problem needs to be restricted to
     that subsystem and not propagated to the Internet.

     The same algorithm identifiers are used for identifying a public key,
     a private key, and a signature (for the two EdDSA related OIDs).
     Additional encoding information is provided below for each of these
     locations.

     id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
     id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
     id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
     id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- RFC 8410 Section 3: id-Ed448, 1.3.101.113. -/
def oidEd448 : Oid := ⟨[1, 3, 101, 113]⟩
/- RFC text (verbatim):
RFC 8017 A.2.3:
  A.2.3.  RSASSA-PSS

     The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
     encryption scheme.

         id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

     RSASSA-PSS-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
         saltLength         [2] INTEGER            DEFAULT 20,
         trailerField       [3] TrailerField       DEFAULT trailerFieldBC
     }

     The fields of type RSASSA-PSS-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
        Appendix A.2.1).  The default hash function is SHA-1.

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
        (see Appendix A.2.1).  The default mask generation function is
        MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
        generation functions based on a hash function), it is RECOMMENDED
        that the underlying hash function be the same as the one
        identified by hashAlgorithm; see Note 2 in Section 9.1 for further
        comments.

     o  saltLength is the octet length of the salt.  It SHALL be an
        integer.  For a given hashAlgorithm, the default value of
        saltLength is the octet length of the hash value.  Unlike the
        other fields of type RSASSA-PSS-params, saltLength does not need
        to be fixed for a given RSA key pair.

     o  trailerField is the trailer field number, for compatibility with
        IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
        document, which represents the trailer field with hexadecimal
        value 0xbc.  Other trailer fields (including the trailer field
        HashID || 0xcc in IEEE 1363a) are not supported in this document.

         TrailerField ::= INTEGER { trailerFieldBC(1) }

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

         rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
             algorithm   id-RSASSA-PSS,
             parameters  RSASSA-PSS-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 saltLength          20,
                 trailerField        trailerFieldBC
             }
         }

         RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
             {PKCS1Algorithms}
         }

     Note: In some applications, the hash function underlying a signature
     scheme is identified separately from the rest of the operations in
     the signature scheme.  For instance, in PKCS #7 [RFC2315], a hash
     function identifier is placed before the message and a "digest
     encryption" algorithm identifier (indicating the rest of the
     operations) is carried with the signature.  In order for PKCS #7 to
     support the RSASSA-PSS signature scheme, an object identifier would
     need to be defined for the operations in RSASSA-PSS after the hash
     function (analogous to the RSAEncryption OID for the
     RSASSA-PKCS1-v1_5 scheme).  S/MIME Cryptographic Message Syntax (CMS)
     [RFC5652] takes a different approach.  Although a hash function
     identifier is placed before the message, an algorithm identifier for
     the full signature scheme may be carried with a CMS signature (this
     is done for DSA signatures).  Following this convention, the
     id-RSASSA-PSS OID can be used to identify RSASSA-PSS signatures in
     CMS.  Since CMS is considered the successor to PKCS #7 and new
     developments such as the addition of support for RSASSA-PSS will be
     pursued with respect to CMS rather than PKCS #7, an OID for the "rest
     of" RSASSA-PSS is not defined in this version of PKCS #1.
-/
/-- RFC 8017 A.2.3: `id-RSASSA-PSS ::= { pkcs-1 10 }`, 1.2.840.113549.1.1.10. -/
def oidRsassaPss : Oid := ⟨[1, 2, 840, 113549, 1, 1, 10]⟩
/- RFC text (verbatim):
RFC 8017 B.2.1:
  B.2.1.  MGF1

     MGF1 is a mask generation function based on a hash function.

     MGF1 (mgfSeed, maskLen)

     Options:

        Hash     hash function (hLen denotes the length in octets of
                 the hash function output)

     Input:

        mgfSeed  seed from which mask is generated, an octet string
        maskLen  intended length in octets of the mask, at most 2^32 hLen

     Output:

        mask     mask, an octet string of length maskLen

     Error: "mask too long"

     Steps:

     1.  If maskLen > 2^32 hLen, output "mask too long" and stop.

     2.  Let T be the empty octet string.

     3.  For counter from 0 to \ceil (maskLen / hLen) - 1, do the
         following:

         A.  Convert counter to an octet string C of length 4 octets (see
             Section 4.1):

                C = I2OSP (counter, 4) .

         B.  Concatenate the hash of the seed mgfSeed and C to the octet
             string T:

                T = T || Hash(mgfSeed || C) .

     4.  Output the leading maskLen octets of T as the octet string mask.

     The object identifier id-mgf1 identifies the MGF1 mask generation
     function:

        id-mgf1    OBJECT IDENTIFIER ::= { pkcs-1 8 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier shall have a value of type hashAlgorithm,
     identifying the hash function on which MGF1 is based.
-/
/-- RFC 8017 B.2.1 and Appendix C: `id-mgf1 ::= { pkcs-1 8 }`. -/
def oidMgf1 : Oid := ⟨[1, 2, 840, 113549, 1, 1, 8]⟩

/- RFC text (verbatim):
RFC 8017 A.2.1:
  A.2.1.  RSAES-OAEP

     The object identifier id-RSAES-OAEP identifies the RSAES-OAEP
     encryption scheme.

         id-RSAES-OAEP    OBJECT IDENTIFIER ::= { pkcs-1 7 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSAES-OAEP-params:

     RSAES-OAEP-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm     DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm  DEFAULT mgf1SHA1,
         pSourceAlgorithm   [2] PSourceAlgorithm  DEFAULT pSpecifiedEmpty
     }

     The fields of type RSAES-OAEP-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms.  For
        a discussion of supported hash functions, see Appendix B.1.

         HashAlgorithm ::= AlgorithmIdentifier {
            {OAEP-PSSDigestAlgorithms}
         }

         OAEP-PSSDigestAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-sha1       PARAMETERS NULL }|
             { OID id-sha224     PARAMETERS NULL }|
             { OID id-sha256     PARAMETERS NULL }|
             { OID id-sha384     PARAMETERS NULL }|
             { OID id-sha512     PARAMETERS NULL }|
             { OID id-sha512-224 PARAMETERS NULL }|
             { OID id-sha512-256 PARAMETERS NULL },
             ...  -- Allows for future expansion --
         }

     The default hash function is SHA-1:

         sha1    HashAlgorithm ::= {
             algorithm   id-sha1,
             parameters  SHA1Parameters : NULL
         }

         SHA1Parameters ::= NULL

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set
        PKCS1MGFAlgorithms, which for this version SHALL consist of
        id-mgf1, identifying the MGF1 mask generation function (see
        Appendix B.2.1).  The parameters field associated with id-mgf1
        SHALL be an algorithm ID with an OID in the set
        OAEP-PSSDigestAlgorithms, identifying the hash function on which
        MGF1 is based.

         MaskGenAlgorithm ::= AlgorithmIdentifier { {PKCS1MGFAlgorithms} }

         PKCS1MGFAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-mgf1 PARAMETERS HashAlgorithm },
             ...  -- Allows for future expansion --
         }

     o  The default mask generation function is MGF1 with SHA-1:

         mgf1SHA1    MaskGenAlgorithm ::= {
             algorithm   id-mgf1,
             parameters  HashAlgorithm : sha1
         }

     o  pSourceAlgorithm identifies the source (and possibly the value) of
        the label L.  It SHALL be an algorithm ID with an OID in the set
        PKCS1PSourceAlgorithms, which for this version SHALL consist of
        id-pSpecified, indicating that the label is specified explicitly.
        The parameters field associated with id-pSpecified SHALL have a
        value of type OCTET STRING, containing the label.  In previous
        versions of this specification, the term "encoding parameters" was
        used rather than "label", hence the name of the type below.

         PSourceAlgorithm ::= AlgorithmIdentifier {
            {PKCS1PSourceAlgorithms}
         }

         PKCS1PSourceAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-pSpecified PARAMETERS EncodingParameters },
             ...  -- Allows for future expansion --
         }

         id-pSpecified    OBJECT IDENTIFIER ::= { pkcs-1 9 }

         EncodingParameters ::= OCTET STRING(SIZE(0..MAX))

     o  The default label is an empty string (so that lHash will contain
        the hash of the empty string):

         pSpecifiedEmpty    PSourceAlgorithm ::= {
             algorithm   id-pSpecified,
             parameters  EncodingParameters : emptyString
         }

         emptyString    EncodingParameters ::= ''H

     If all of the default values of the fields in RSAES-OAEP-params are
     used, then the algorithm identifier will have the following value:

         rSAES-OAEP-Default-Identifier    RSAES-AlgorithmIdentifier ::= {
             algorithm   id-RSAES-OAEP,
             parameters  RSAES-OAEP-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 pSourceAlgorithm    pSpecifiedEmpty
             }
         }

         RSAES-AlgorithmIdentifier ::= AlgorithmIdentifier  {
             {PKCS1Algorithms}
         }
-/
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

/- RFC text (verbatim):
RFC 8017 B.1:
  B.1.  Hash Functions

     Hash functions are used in the operations contained in Sections 7 and
     9.  Hash functions are deterministic, meaning that the output is
     completely determined by the input.  Hash functions take octet
     strings of variable length and generate fixed-length octet strings.
     The hash functions used in the operations contained in Sections 7 and
     9 should generally be collision-resistant.  This means that it is
     infeasible to find two distinct inputs to the hash function that
     produce the same output.  A collision-resistant hash function also
     has the desirable property of being one-way; this means that given an
     output, it is infeasible to find an input whose hash is the specified
     output.  In addition to the requirements, the hash function should
     yield a mask generation function (Appendix B.2) with pseudorandom
     output.

     Nine hash functions are given as examples for the encoding methods in
     this document: MD2 [RFC1319] (which was retired by [RFC6149]), MD5
     [RFC1321], SHA-1, SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224,
     and SHA-512/256 [SHS].  For the RSAES-OAEP encryption scheme and
     EMSA-PSS encoding method, only SHA-1, SHA-224, SHA-256, SHA-384, SHA-
     512, SHA-512/224, and SHA-512/256 are RECOMMENDED.  For the EMSA-
     PKCS1-v1_5 encoding method, SHA-224, SHA-256, SHA-384, SHA-512, SHA-
     512/224, and SHA-512/256 are RECOMMENDED for new applications.  MD2,
     MD5, and SHA-1 are recommended only for compatibility with existing
     applications based on PKCS #1 v1.5.

     The object identifiers id-md2, id-md5, id-sha1, id-sha224, id-sha256,
     id-sha384, id-sha512, id-sha512/224, and id-sha512/256 identify the
     respective hash functions:

         id-md2      OBJECT IDENTIFIER ::= {
             iso (1) member-body (2) us (840) rsadsi (113549)
             digestAlgorithm (2) 2
         }

         id-md5      OBJECT IDENTIFIER ::= {
             iso (1) member-body (2) us (840) rsadsi (113549)
             digestAlgorithm (2) 5
         }

         id-sha1    OBJECT IDENTIFIER ::= {
             iso(1) identified-organization(3) oiw(14) secsig(3)
              algorithms(2) 26
         }

         id-sha224    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 4
         }

         id-sha256    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 1
         }

         id-sha384    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 2
         }

         id-sha512    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 3
         }

         id-sha512-224    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 5
         }

         id-sha512-256    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 6
         }

     The parameters field associated with these OIDs in a value of type
     AlgorithmIdentifier SHALL have a value of type NULL.

     The parameters field associated with id-md2 and id-md5 in a value of
     type AlgorithmIdentifier shall have a value of type NULL.

     The parameters field associated with id-sha1, id-sha224, id-sha256,
     id-sha384, id-sha512, id-sha512/224, and id-sha512/256 should
     generally be omitted, but if present, it shall have a value of type
     NULL.

     This is to align with the definitions originally promulgated by NIST.
     For the SHA algorithms, implementations MUST accept
     AlgorithmIdentifier values both without parameters and with NULL
     parameters.

     Exception: When formatting the DigestInfoValue in EMSA-PKCS1-v1_5
     (see Section 9.2), the parameters field associated with id-sha1,
     id-sha224, id-sha256, id-sha384, id-sha512, id-sha512/224, and
     id-sha512/256 shall have a value of type NULL.  This is to maintain
     compatibility with existing implementations and with the numeric
     information values already published for EMSA-PKCS1-v1_5, which are
     also reflected in IEEE 1363a [IEEE1363A].

     Note: Version 1.5 of PKCS #1 also allowed for the use of MD4 in
     signature schemes.  The cryptanalysis of MD4 has progressed
     significantly in the intervening years.  For example, Dobbertin [MD4]
     demonstrated how to find collisions for MD4 and that the first two
     rounds of MD4 are not one-way [MD4FIRST].  Because of these results
     and others (e.g., [MD4LAST]), MD4 is NOT RECOMMENDED.

     Further advances have been made in the cryptanalysis of MD2 and MD5,
     especially after the findings of Stevens et al.  [PREFIX] on chosen-

     prefix collisions on MD5.  MD2 and MD5 should be considered
     cryptographically broken and removed from existing applications.
     This version of the standard supports MD2 and MD5 just for backwards-
     compatibility reasons.

     There have also been advances in the cryptanalysis of SHA-1.
     Particularly, the results of Wang et al.  [SHA1CRYPT] (which have
     been independently verified by M.  Cochran in his analysis [COCHRAN])
     on using a differential path to find collisions in SHA-1, which
     conclude that the security strength of the SHA-1 hashing algorithm is
     significantly reduced.  However, this reduction is not significant
     enough to warrant the removal of SHA-1 from existing applications,
     but its usage is only recommended for backwards-compatibility
     reasons.

     To address these concerns, only SHA-224, SHA-256, SHA-384, SHA-512,
     SHA-512/224, and SHA-512/256 are RECOMMENDED for new applications.
     As of today, the best (known) collision attacks against these hash
     functions are generic attacks with complexity 2L/2, where L is the
     bit length of the hash output.  For the signature schemes in this
     document, a collision attack is easily translated into a signature
     forgery.  Therefore, the value L / 2 should be at least equal to the
     desired security level in bits of the signature scheme (a security
     level of B bits means that the best attack has complexity 2B).  The
     same rule of thumb can be applied to RSAES-OAEP; it is RECOMMENDED
     that the bit length of the seed (which is equal to the bit length of
     the hash output) be twice the desired security level in bits.
-/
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

/- RFC text (verbatim):
RFC 8017 A.2.3:
  A.2.3.  RSASSA-PSS

     The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
     encryption scheme.

         id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

     RSASSA-PSS-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
         saltLength         [2] INTEGER            DEFAULT 20,
         trailerField       [3] TrailerField       DEFAULT trailerFieldBC
     }

     The fields of type RSASSA-PSS-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
        Appendix A.2.1).  The default hash function is SHA-1.

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
        (see Appendix A.2.1).  The default mask generation function is
        MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
        generation functions based on a hash function), it is RECOMMENDED
        that the underlying hash function be the same as the one
        identified by hashAlgorithm; see Note 2 in Section 9.1 for further
        comments.

     o  saltLength is the octet length of the salt.  It SHALL be an
        integer.  For a given hashAlgorithm, the default value of
        saltLength is the octet length of the hash value.  Unlike the
        other fields of type RSASSA-PSS-params, saltLength does not need
        to be fixed for a given RSA key pair.

     o  trailerField is the trailer field number, for compatibility with
        IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
        document, which represents the trailer field with hexadecimal
        value 0xbc.  Other trailer fields (including the trailer field
        HashID || 0xcc in IEEE 1363a) are not supported in this document.

         TrailerField ::= INTEGER { trailerFieldBC(1) }

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

         rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
             algorithm   id-RSASSA-PSS,
             parameters  RSASSA-PSS-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 saltLength          20,
                 trailerField        trailerFieldBC
             }
         }

         RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
             {PKCS1Algorithms}
         }

     Note: In some applications, the hash function underlying a signature
     scheme is identified separately from the rest of the operations in
     the signature scheme.  For instance, in PKCS #7 [RFC2315], a hash
     function identifier is placed before the message and a "digest
     encryption" algorithm identifier (indicating the rest of the
     operations) is carried with the signature.  In order for PKCS #7 to
     support the RSASSA-PSS signature scheme, an object identifier would
     need to be defined for the operations in RSASSA-PSS after the hash
     function (analogous to the RSAEncryption OID for the
     RSASSA-PKCS1-v1_5 scheme).  S/MIME Cryptographic Message Syntax (CMS)
     [RFC5652] takes a different approach.  Although a hash function
     identifier is placed before the message, an algorithm identifier for
     the full signature scheme may be carried with a CMS signature (this
     is done for DSA signatures).  Following this convention, the
     id-RSASSA-PSS OID can be used to identify RSASSA-PSS signatures in
     CMS.  Since CMS is considered the successor to PKCS #7 and new
     developments such as the addition of support for RSASSA-PSS will be
     pursued with respect to CMS rather than PKCS #7, an OID for the "rest
     of" RSASSA-PSS is not defined in this version of PKCS #1.
-/
def allDigests : List Digest := [.sha1, .sha224, .sha256, .sha384, .sha512, .sha512_224, .sha512_256]

/- RFC text (verbatim):
X.690 8.8.2:
  8.8.2        The contents octets shall not contain any octets.
        NOTE – The length octet is zero.

  EXAMPLE
  If of type NULL, the NULL value can be encoded as:
               Null Length
               0516 0016
-/
/-- A NULL value as a tree. -/
def nullTlv : Node := .prim ⟨.universal, 5⟩ []

/- RFC text (verbatim):
RFC 8017 A.2.1:
  A.2.1.  RSAES-OAEP

     The object identifier id-RSAES-OAEP identifies the RSAES-OAEP
     encryption scheme.

         id-RSAES-OAEP    OBJECT IDENTIFIER ::= { pkcs-1 7 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSAES-OAEP-params:

     RSAES-OAEP-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm     DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm  DEFAULT mgf1SHA1,
         pSourceAlgorithm   [2] PSourceAlgorithm  DEFAULT pSpecifiedEmpty
     }

     The fields of type RSAES-OAEP-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms.  For
        a discussion of supported hash functions, see Appendix B.1.

         HashAlgorithm ::= AlgorithmIdentifier {
            {OAEP-PSSDigestAlgorithms}
         }

         OAEP-PSSDigestAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-sha1       PARAMETERS NULL }|
             { OID id-sha224     PARAMETERS NULL }|
             { OID id-sha256     PARAMETERS NULL }|
             { OID id-sha384     PARAMETERS NULL }|
             { OID id-sha512     PARAMETERS NULL }|
             { OID id-sha512-224 PARAMETERS NULL }|
             { OID id-sha512-256 PARAMETERS NULL },
             ...  -- Allows for future expansion --
         }

     The default hash function is SHA-1:

         sha1    HashAlgorithm ::= {
             algorithm   id-sha1,
             parameters  SHA1Parameters : NULL
         }

         SHA1Parameters ::= NULL

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set
        PKCS1MGFAlgorithms, which for this version SHALL consist of
        id-mgf1, identifying the MGF1 mask generation function (see
        Appendix B.2.1).  The parameters field associated with id-mgf1
        SHALL be an algorithm ID with an OID in the set
        OAEP-PSSDigestAlgorithms, identifying the hash function on which
        MGF1 is based.

         MaskGenAlgorithm ::= AlgorithmIdentifier { {PKCS1MGFAlgorithms} }

         PKCS1MGFAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-mgf1 PARAMETERS HashAlgorithm },
             ...  -- Allows for future expansion --
         }

     o  The default mask generation function is MGF1 with SHA-1:

         mgf1SHA1    MaskGenAlgorithm ::= {
             algorithm   id-mgf1,
             parameters  HashAlgorithm : sha1
         }

     o  pSourceAlgorithm identifies the source (and possibly the value) of
        the label L.  It SHALL be an algorithm ID with an OID in the set
        PKCS1PSourceAlgorithms, which for this version SHALL consist of
        id-pSpecified, indicating that the label is specified explicitly.
        The parameters field associated with id-pSpecified SHALL have a
        value of type OCTET STRING, containing the label.  In previous
        versions of this specification, the term "encoding parameters" was
        used rather than "label", hence the name of the type below.

         PSourceAlgorithm ::= AlgorithmIdentifier {
            {PKCS1PSourceAlgorithms}
         }

         PKCS1PSourceAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-pSpecified PARAMETERS EncodingParameters },
             ...  -- Allows for future expansion --
         }

         id-pSpecified    OBJECT IDENTIFIER ::= { pkcs-1 9 }

         EncodingParameters ::= OCTET STRING(SIZE(0..MAX))

     o  The default label is an empty string (so that lHash will contain
        the hash of the empty string):

         pSpecifiedEmpty    PSourceAlgorithm ::= {
             algorithm   id-pSpecified,
             parameters  EncodingParameters : emptyString
         }

         emptyString    EncodingParameters ::= ''H

     If all of the default values of the fields in RSAES-OAEP-params are
     used, then the algorithm identifier will have the following value:

         rSAES-OAEP-Default-Identifier    RSAES-AlgorithmIdentifier ::= {
             algorithm   id-RSAES-OAEP,
             parameters  RSAES-OAEP-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 pSourceAlgorithm    pSpecifiedEmpty
             }
         }

         RSAES-AlgorithmIdentifier ::= AlgorithmIdentifier  {
             {PKCS1Algorithms}
         }
-/
/-- RFC 8017 A.2.1: the default hash, `sha1 HashAlgorithm ::= { algorithm
id-sha1, parameters SHA1Parameters : NULL }`. -/
def sha1Default : AlgId := ⟨Digest.sha1.oid, some nullTlv⟩

/- RFC text (verbatim):
RFC 8017 A.2.1:
  A.2.1.  RSAES-OAEP

     The object identifier id-RSAES-OAEP identifies the RSAES-OAEP
     encryption scheme.

         id-RSAES-OAEP    OBJECT IDENTIFIER ::= { pkcs-1 7 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSAES-OAEP-params:

     RSAES-OAEP-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm     DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm  DEFAULT mgf1SHA1,
         pSourceAlgorithm   [2] PSourceAlgorithm  DEFAULT pSpecifiedEmpty
     }

     The fields of type RSAES-OAEP-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms.  For
        a discussion of supported hash functions, see Appendix B.1.

         HashAlgorithm ::= AlgorithmIdentifier {
            {OAEP-PSSDigestAlgorithms}
         }

         OAEP-PSSDigestAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-sha1       PARAMETERS NULL }|
             { OID id-sha224     PARAMETERS NULL }|
             { OID id-sha256     PARAMETERS NULL }|
             { OID id-sha384     PARAMETERS NULL }|
             { OID id-sha512     PARAMETERS NULL }|
             { OID id-sha512-224 PARAMETERS NULL }|
             { OID id-sha512-256 PARAMETERS NULL },
             ...  -- Allows for future expansion --
         }

     The default hash function is SHA-1:

         sha1    HashAlgorithm ::= {
             algorithm   id-sha1,
             parameters  SHA1Parameters : NULL
         }

         SHA1Parameters ::= NULL

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set
        PKCS1MGFAlgorithms, which for this version SHALL consist of
        id-mgf1, identifying the MGF1 mask generation function (see
        Appendix B.2.1).  The parameters field associated with id-mgf1
        SHALL be an algorithm ID with an OID in the set
        OAEP-PSSDigestAlgorithms, identifying the hash function on which
        MGF1 is based.

         MaskGenAlgorithm ::= AlgorithmIdentifier { {PKCS1MGFAlgorithms} }

         PKCS1MGFAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-mgf1 PARAMETERS HashAlgorithm },
             ...  -- Allows for future expansion --
         }

     o  The default mask generation function is MGF1 with SHA-1:

         mgf1SHA1    MaskGenAlgorithm ::= {
             algorithm   id-mgf1,
             parameters  HashAlgorithm : sha1
         }

     o  pSourceAlgorithm identifies the source (and possibly the value) of
        the label L.  It SHALL be an algorithm ID with an OID in the set
        PKCS1PSourceAlgorithms, which for this version SHALL consist of
        id-pSpecified, indicating that the label is specified explicitly.
        The parameters field associated with id-pSpecified SHALL have a
        value of type OCTET STRING, containing the label.  In previous
        versions of this specification, the term "encoding parameters" was
        used rather than "label", hence the name of the type below.

         PSourceAlgorithm ::= AlgorithmIdentifier {
            {PKCS1PSourceAlgorithms}
         }

         PKCS1PSourceAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-pSpecified PARAMETERS EncodingParameters },
             ...  -- Allows for future expansion --
         }

         id-pSpecified    OBJECT IDENTIFIER ::= { pkcs-1 9 }

         EncodingParameters ::= OCTET STRING(SIZE(0..MAX))

     o  The default label is an empty string (so that lHash will contain
        the hash of the empty string):

         pSpecifiedEmpty    PSourceAlgorithm ::= {
             algorithm   id-pSpecified,
             parameters  EncodingParameters : emptyString
         }

         emptyString    EncodingParameters ::= ''H

     If all of the default values of the fields in RSAES-OAEP-params are
     used, then the algorithm identifier will have the following value:

         rSAES-OAEP-Default-Identifier    RSAES-AlgorithmIdentifier ::= {
             algorithm   id-RSAES-OAEP,
             parameters  RSAES-OAEP-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 pSourceAlgorithm    pSpecifiedEmpty
             }
         }

         RSAES-AlgorithmIdentifier ::= AlgorithmIdentifier  {
             {PKCS1Algorithms}
         }
-/
/-- RFC 8017 A.2.1: the default mask generation function, `mgf1SHA1 ::= {
algorithm id-mgf1, parameters HashAlgorithm : sha1 }`; the parameters value
is the AlgorithmIdentifier `sha1` as a tree. -/
def mgf1Sha1Default : AlgId :=
  ⟨oidMgf1, some (.cons ⟨.universal, 16⟩ [.prim ⟨.universal, 6⟩ Digest.sha1.oid.content, nullTlv])⟩

/- RFC text (verbatim):
RFC 8017 A.2.3:
  A.2.3.  RSASSA-PSS

     The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
     encryption scheme.

         id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

     RSASSA-PSS-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
         saltLength         [2] INTEGER            DEFAULT 20,
         trailerField       [3] TrailerField       DEFAULT trailerFieldBC
     }

     The fields of type RSASSA-PSS-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
        Appendix A.2.1).  The default hash function is SHA-1.

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
        (see Appendix A.2.1).  The default mask generation function is
        MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
        generation functions based on a hash function), it is RECOMMENDED
        that the underlying hash function be the same as the one
        identified by hashAlgorithm; see Note 2 in Section 9.1 for further
        comments.

     o  saltLength is the octet length of the salt.  It SHALL be an
        integer.  For a given hashAlgorithm, the default value of
        saltLength is the octet length of the hash value.  Unlike the
        other fields of type RSASSA-PSS-params, saltLength does not need
        to be fixed for a given RSA key pair.

     o  trailerField is the trailer field number, for compatibility with
        IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
        document, which represents the trailer field with hexadecimal
        value 0xbc.  Other trailer fields (including the trailer field
        HashID || 0xcc in IEEE 1363a) are not supported in this document.

         TrailerField ::= INTEGER { trailerFieldBC(1) }

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

         rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
             algorithm   id-RSASSA-PSS,
             parameters  RSASSA-PSS-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 saltLength          20,
                 trailerField        trailerFieldBC
             }
         }

         RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
             {PKCS1Algorithms}
         }

     Note: In some applications, the hash function underlying a signature
     scheme is identified separately from the rest of the operations in
     the signature scheme.  For instance, in PKCS #7 [RFC2315], a hash
     function identifier is placed before the message and a "digest
     encryption" algorithm identifier (indicating the rest of the
     operations) is carried with the signature.  In order for PKCS #7 to
     support the RSASSA-PSS signature scheme, an object identifier would
     need to be defined for the operations in RSASSA-PSS after the hash
     function (analogous to the RSAEncryption OID for the
     RSASSA-PKCS1-v1_5 scheme).  S/MIME Cryptographic Message Syntax (CMS)
     [RFC5652] takes a different approach.  Although a hash function
     identifier is placed before the message, an algorithm identifier for
     the full signature scheme may be carried with a CMS signature (this
     is done for DSA signatures).  Following this convention, the
     id-RSASSA-PSS OID can be used to identify RSASSA-PSS signatures in
     CMS.  Since CMS is considered the successor to PKCS #7 and new
     developments such as the addition of support for RSASSA-PSS will be
     pursued with respect to CMS rather than PKCS #7, an OID for the "rest
     of" RSASSA-PSS is not defined in this version of PKCS #1.
-/
/-- RFC 8017 A.2.3: RSASSA-PSS-params, every field with its DEFAULT applied
when absent. -/
structure PssParams where
  hashAlgorithm : AlgId
  maskGenAlgorithm : AlgId
  saltLength : Int
  trailerField : Int

/- RFC text (verbatim):
RFC 8017 A.2.3:
  A.2.3.  RSASSA-PSS

     The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
     encryption scheme.

         id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

     RSASSA-PSS-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
         saltLength         [2] INTEGER            DEFAULT 20,
         trailerField       [3] TrailerField       DEFAULT trailerFieldBC
     }

     The fields of type RSASSA-PSS-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
        Appendix A.2.1).  The default hash function is SHA-1.

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
        (see Appendix A.2.1).  The default mask generation function is
        MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
        generation functions based on a hash function), it is RECOMMENDED
        that the underlying hash function be the same as the one
        identified by hashAlgorithm; see Note 2 in Section 9.1 for further
        comments.

     o  saltLength is the octet length of the salt.  It SHALL be an
        integer.  For a given hashAlgorithm, the default value of
        saltLength is the octet length of the hash value.  Unlike the
        other fields of type RSASSA-PSS-params, saltLength does not need
        to be fixed for a given RSA key pair.

     o  trailerField is the trailer field number, for compatibility with
        IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
        document, which represents the trailer field with hexadecimal
        value 0xbc.  Other trailer fields (including the trailer field
        HashID || 0xcc in IEEE 1363a) are not supported in this document.

         TrailerField ::= INTEGER { trailerFieldBC(1) }

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

         rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
             algorithm   id-RSASSA-PSS,
             parameters  RSASSA-PSS-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 saltLength          20,
                 trailerField        trailerFieldBC
             }
         }

         RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
             {PKCS1Algorithms}
         }

     Note: In some applications, the hash function underlying a signature
     scheme is identified separately from the rest of the operations in
     the signature scheme.  For instance, in PKCS #7 [RFC2315], a hash
     function identifier is placed before the message and a "digest
     encryption" algorithm identifier (indicating the rest of the
     operations) is carried with the signature.  In order for PKCS #7 to
     support the RSASSA-PSS signature scheme, an object identifier would
     need to be defined for the operations in RSASSA-PSS after the hash
     function (analogous to the RSAEncryption OID for the
     RSASSA-PKCS1-v1_5 scheme).  S/MIME Cryptographic Message Syntax (CMS)
     [RFC5652] takes a different approach.  Although a hash function
     identifier is placed before the message, an algorithm identifier for
     the full signature scheme may be carried with a CMS signature (this
     is done for DSA signatures).  Following this convention, the
     id-RSASSA-PSS OID can be used to identify RSASSA-PSS signatures in
     CMS.  Since CMS is considered the successor to PKCS #7 and new
     developments such as the addition of support for RSASSA-PSS will be
     pursued with respect to CMS rather than PKCS #7, an OID for the "rest
     of" RSASSA-PSS is not defined in this version of PKCS #1.

RFC 4055 3.1:
  3.1.  RSASSA-PSS Public Keys

     When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
     MUST employ the RSASSA-PSS-params syntax.  The parameters may be
     either absent or present when used as subject public key information.
     The parameters MUST be present when used in the algorithm identifier
     associated with a signature value.

     When signing, it is RECOMMENDED that the parameters, except for
     possibly saltLength, remain fixed for all usages of a given RSA key
     pair.

        id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }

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
           the default hash function is SHA-1.  Implementations MUST
           support SHA-1 and MAY support any of the other one-way hash
           functions listed in Section 2.1.  Implementations that perform
           signature generation MUST omit the hashAlgorithm field when
           SHA-1 is used, indicating that the default algorithm was used.
           Implementations that perform signature validation MUST
           recognize both the sha1Identifier algorithm identifier and an
           absent hashAlgorithm field as an indication that SHA-1 was
           used.

        maskGenAlgorithm

           The maskGenAlgorithm field identifies the mask generation
           function.  The default mask generation function is MGF1 with
           SHA-1.  For MGF1, it is strongly RECOMMENDED that the
           underlying hash function be the same as the one identified by
           hashAlgorithm.  Implementations MUST support MGF1.  MGF1
           requires a one-way hash function that is identified in the
           parameters field of the MGF1 algorithm identifier.
           Implementations MUST support SHA-1 and MAY support any of the

           other one-way hash functions listed in section Section 2.1.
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

        saltLength

           The saltLength field is the octet length of the salt.  For a
           given hashAlgorithm, the recommended value of saltLength is the
           number of octets in the hash value.  Unlike the other fields of
           type RSASSA-PSS-params, saltLength does not need to be fixed
           for a given RSA key pair; a different value could be used for
           each RSASSA-PSS signature generated.

        trailerField

           The trailerField field is an integer.  It provides
           compatibility with IEEE Std 1363a-2004 [P1363A].  The value
           MUST be 1, which represents the trailer field with hexadecimal
           value 0xBC.  Other trailer fields, including the trailer field
           composed of HashID concatenated with 0xCC that is specified in
           IEEE Std 1363a, are not supported.  Implementations that
           perform signature generation MUST omit the trailerField field,
           indicating that the default trailer field value was used.
           Implementations that perform signature validation MUST
           recognize both a present trailerField field with value 1 and an
           absent trailerField field.

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

        rSASSA-PSS-Default-Identifier  AlgorithmIdentifier  ::=  {
                             id-RSASSA-PSS, rSASSA-PSS-Default-Params }

        rSASSA-PSS-Default-Params RSASSA-PSS-Params ::= {
                             sha1Identifier, mgf1SHA1Identifier, 20, 1}
-/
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
def PssParamsTlv (r : Rules) (t : Node) (p : PssParams) : Prop :=
  ∃ a b c d, t = .cons ⟨.universal, 16⟩ (a ++ b ++ c ++ d) ∧
    DefaultComp r 0 AlgIdTlv sha1Default a p.hashAlgorithm ∧
    DefaultComp r 1 AlgIdTlv mgf1Sha1Default b p.maskGenAlgorithm ∧
    DefaultComp r 2 UIntNode 20 c p.saltLength ∧
    DefaultComp r 3 UIntNode 1 d p.trailerField

/- RFC text (verbatim):
RFC 5915 1:
  1.  Introduction

     This document specifies a syntax and semantics for Elliptic Curve
     (EC) private key information.  EC private key information includes a
     private key and parameters.  Additionally, it may include the
     corresponding public key.  The syntax and semantics defined herein
     are based on similar syntax and semantics defined by the Standards
     for Efficient Cryptography Group (SECG) [SECG1].

     Most Public Key Infrastructures (PKIs) mandate local key generation;
     however, there are some PKIs that also support centralized key
     generation (e.g., the public-private key pair is generated by a
     Certification Authority).  The structure defined in this document
     allows the entity that generates the private and public keys to
     distribute the key pair and the associated domain parameters.

     This syntax is useful when distributing EC private keys using
     PrivateKeyInfo, as defined in PKCS #8 [RFC5208].  Distributing an EC
     private key with PKCS#8 [RFC5208] involves including:

     a) id-ecPublicKey, id-ecDH, or id-ecMQV (from [RFC5480]) with the
        namedCurve as the parameters in the privateKeyAlgorithm field; and
     b) ECPrivateKey in the PrivateKey field, which is an OCTET STRING.

     When an EC public key is included in the distributed PrivateKeyInfo,
     the publicKey field in ECPrivateKey is used.
-/
/-- The EC algorithms that carry an ECPrivateKey (RFC 5915 Section 1 a). -/
inductive EcAlg
  | ecPublicKey
  | ecDH
  | ecMQV
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5480 2.1.1.1:
  2.1.1.1.  Named Curve

     The namedCurve field in ECParameters uses object identifiers to name
     well-known curves.  This document publishes curve identifiers for the
     fifteen NIST-recommended curves [FIPS186-3].  Other documents can
     publish other name curve identifiers.  The NIST-named curves are:

       -- Note that in [X9.62] the curves are referred to as 'ansiX9' as
       -- opposed to 'sec'.  For example, secp192r1 is the same curve as
       -- ansix9p192r1.

       -- Note that in [PKI-ALG] the secp192r1 curve was referred to as
       -- prime192v1 and the secp256r1 curve was referred to as
       -- prime256v1.

       -- Note that [FIPS186-3] refers to secp192r1 as P-192, secp224r1 as
       -- P-224, secp256r1 as P-256, secp384r1 as P-384, and secp521r1 as
       -- P-521.

       secp192r1 OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
         prime(1) 1 }

       sect163k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 1 }

       sect163r2 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 15 }

       secp224r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 33 }

       sect233k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 26 }

       sect233r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 27 }

       secp256r1 OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
         prime(1) 7 }

       sect283k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 16 }

       sect283r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 17 }

       secp384r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 34 }

       sect409k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 36 }

       sect409r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 37 }

       secp521r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 35 }

       sect571k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 38 }

       sect571r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 39 }
-/
/-- The named curves in scope (RFC 5480 Section 2.1.1.1). -/
inductive Curve
  | p256
  | p384
  | p521
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 5480 2.1.1.1:
  2.1.1.1.  Named Curve

     The namedCurve field in ECParameters uses object identifiers to name
     well-known curves.  This document publishes curve identifiers for the
     fifteen NIST-recommended curves [FIPS186-3].  Other documents can
     publish other name curve identifiers.  The NIST-named curves are:

       -- Note that in [X9.62] the curves are referred to as 'ansiX9' as
       -- opposed to 'sec'.  For example, secp192r1 is the same curve as
       -- ansix9p192r1.

       -- Note that in [PKI-ALG] the secp192r1 curve was referred to as
       -- prime192v1 and the secp256r1 curve was referred to as
       -- prime256v1.

       -- Note that [FIPS186-3] refers to secp192r1 as P-192, secp224r1 as
       -- P-224, secp256r1 as P-256, secp384r1 as P-384, and secp521r1 as
       -- P-521.

       secp192r1 OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
         prime(1) 1 }

       sect163k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 1 }

       sect163r2 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 15 }

       secp224r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 33 }

       sect233k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 26 }

       sect233r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 27 }

       secp256r1 OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
         prime(1) 7 }

       sect283k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 16 }

       sect283r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 17 }

       secp384r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 34 }

       sect409k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 36 }

       sect409r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 37 }

       secp521r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 35 }

       sect571k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 38 }

       sect571r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 39 }
-/
/-- RFC 5480 Section 2.1.1.1: secp256r1 1.2.840.10045.3.1.7, secp384r1
1.3.132.0.34, secp521r1 1.3.132.0.35. -/
def Curve.oid : Curve → Oid
  | .p256 => ⟨[1, 2, 840, 10045, 3, 1, 7]⟩
  | .p384 => ⟨[1, 3, 132, 0, 34]⟩
  | .p521 => ⟨[1, 3, 132, 0, 35]⟩

/- RFC text (verbatim):
FIPS 186-4 D.1.2:
  D.1.2 Curves over Prime Fields
  For each prime p, a pseudo-random curve
                                              E : y2 ≡ x3 – 3x +b (mod p)
  of prime order n is listed 4. (Thus, for these curves, the cofactor is always h = 1.) The following
  parameters are given:
         •   The prime modulus p
         •   The order n
         •   The 160-bit input seed SEED to the SHA-1 based algorithm (i.e., the domain parameter
             seed)
         •   The output c of the SHA-1 based algorithm

  4
      The selection a ≡ -3 for the coefficient of x was made for reasons of efficiency; see IEEE Std 1363-2000.

                                                             89
       •   The coefficient b (satisfying b2 c ≡ –27 (mod p))
       •   The base point x coordinate G x
       •   The base point y coordinate G y
  The integers p and n are given in decimal form; bit strings and field elements are given in
  hexadecimal.

SEC 2 2.4:
  2.4     Recommended 256-bit Elliptic Curve Domain Parameters over Fp
  This section specifies the two recommended 256-bit elliptic curve domain parameters over Fp in
  this document: parameters secp256k1 associated with a Koblitz curve, and verifiably random
  parameters secp256r1.
  Section 2.4.1 specifies the elliptic curve domain parameters secp256k1, and Section 2.4.2 specifies
  the elliptic curve domain parameters secp256r1.
-/
/-- The order n of the base point (FIPS 186-4 D.1.2, SEC 2 2.4). -/
def Curve.order : Curve → Nat
  | .p256 => 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
  | .p384 => 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
  | .p521 => 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
/-- RFC 5915 Section 3: the privateKey octet string has length
`ceiling(log2(n)/8)`. For n not a power of two (each order is an odd prime)
this is `ceiling(bitlength(n)/8)`, and `bitlength(n) = log2(n) + 1` with the
floor `Nat.log2`. -/
def Curve.privateKeyLength (c : Curve) : Nat := (Nat.log2 c.order + 8) / 8

/- RFC text (verbatim):
SEC 1 2.3.5:
  2.3.5     Field-Element-to-Octet-String Conversion

  Field elements should be converted to octet strings as described in this section. Informally the
  idea is that, if the field is Fp , convert the integer to an octet string, and if the field is F2m , view the
  coefficients of the polynomial as a bit string with the highest degree term on the left and convert
  the bit string to an octet string. Formally the conversion routine is specified as follows:
  Input: An element a of the field Fq .
  Output: An octet string M of length mlen = d(log2 q)/8e octets.
  Actions: Convert a to an octet string M = M0 M1 . . . Mmlen−1 as follows:

     1. If q = p is an odd prime, then a is an integer in the interval [0, p − 1]. Convert a to M using
        the conversion routine specified in Section 2.3.7 (with a and mlen as inputs). Output M .

     2. If q = 2m , then a = am−1 xm−1 + · · · + a1 x + a0 is a binary polynomial. Convert a to M as
        follows:

          2.1. For 0 < i ≤ mlen − 1, let:

                                    Mi = a7+8(mlen−1−i) a6+8(mlen−1−i) . . . a8(mlen−1−i) .

          2.2. Let M0 have its leftmost 8(mlen) − m bits set to 0, and its rightmost 8 − (8(mlen) − m)
               bits set to am−1 am−2 . . . a8(mlen)−8 .
          2.3. Output M .

  Page 12 of 138                                                             §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                          2.3 Data Types and Conversions
-/
/-- Octets of a field element (SEC 1 2.3.5, used by 2.3.3): 32, 48, 66. -/
def Curve.fieldBytes : Curve → Nat
  | .p256 => 32
  | .p384 => 48
  | .p521 => 66

/- RFC text (verbatim):
RFC 5480 2.1.1.1:
  2.1.1.1.  Named Curve

     The namedCurve field in ECParameters uses object identifiers to name
     well-known curves.  This document publishes curve identifiers for the
     fifteen NIST-recommended curves [FIPS186-3].  Other documents can
     publish other name curve identifiers.  The NIST-named curves are:

       -- Note that in [X9.62] the curves are referred to as 'ansiX9' as
       -- opposed to 'sec'.  For example, secp192r1 is the same curve as
       -- ansix9p192r1.

       -- Note that in [PKI-ALG] the secp192r1 curve was referred to as
       -- prime192v1 and the secp256r1 curve was referred to as
       -- prime256v1.

       -- Note that [FIPS186-3] refers to secp192r1 as P-192, secp224r1 as
       -- P-224, secp256r1 as P-256, secp384r1 as P-384, and secp521r1 as
       -- P-521.

       secp192r1 OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
         prime(1) 1 }

       sect163k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 1 }

       sect163r2 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 15 }

       secp224r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 33 }

       sect233k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 26 }

       sect233r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 27 }

       secp256r1 OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) curves(3)
         prime(1) 7 }

       sect283k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 16 }

       sect283r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 17 }

       secp384r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 34 }

       sect409k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 36 }

       sect409r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 37 }

       secp521r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 35 }

       sect571k1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 38 }

       sect571r1 OBJECT IDENTIFIER ::= {
         iso(1) identified-organization(3) certicom(132) curve(0) 39 }
-/
def allCurves : List Curve := [.p256, .p384, .p521]

/- RFC text (verbatim):
RFC 5480 2.1.1:
  2.1.1.  Unrestricted Algorithm Identifier and Parameters

     The "unrestricted" algorithm identifier is:

       id-ecPublicKey OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

     The public key (ECPoint) syntax is described in Section 2.2.

     The parameter for id-ecPublicKey is as follows and MUST always be
     present:

       ECParameters ::= CHOICE {
         namedCurve         OBJECT IDENTIFIER
         -- implicitCurve   NULL
         -- specifiedCurve  SpecifiedECDomain
       }
         -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
         -- Details for SpecifiedECDomain can be found in [X9.62].
         -- Any future additions to this CHOICE should be coordinated
         -- with ANSI X9.

     The fields in ECParameters have the following meanings:

        o namedCurve identifies all the required values for a particular
          set of elliptic curve domain parameters to be represented by an
          object identifier.  This choice MUST be supported.  See Section
          2.1.1.1.

        o implicitCurve allows the elliptic curve domain parameters to be
          inherited.  This choice MUST NOT be used.

        o specifiedCurve, which is of type SpecifiedECDomain type (defined
          in [X9.62]), allows all of the elliptic curve domain parameters
          to be explicitly specified.  This choice MUST NOT be used.  See
          Section 5, "ASN.1 Considerations".

     The addition of any new choices in ECParameters needs to be
     coordinated with ANSI X9.

     The AlgorithmIdentifier within SubjectPublicKeyInfo is the only place
     within a certificate where the elliptic curve domain parameters may
     be located.  If the elliptic curve domain parameters are not present,
     then clients MUST reject the certificate.
-/
/-- The named curve carried by ECParameters, if it is one in scope. -/
def curveOfParams : Option Node → Option Curve
  | some (.prim ⟨.universal, 6⟩ b) => allCurves.find? (fun c => c.oid.content == b)
  | _ => none

/- RFC text (verbatim):
RFC 5480 2.1.1:
  2.1.1.  Unrestricted Algorithm Identifier and Parameters

     The "unrestricted" algorithm identifier is:

       id-ecPublicKey OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

     The public key (ECPoint) syntax is described in Section 2.2.

     The parameter for id-ecPublicKey is as follows and MUST always be
     present:

       ECParameters ::= CHOICE {
         namedCurve         OBJECT IDENTIFIER
         -- implicitCurve   NULL
         -- specifiedCurve  SpecifiedECDomain
       }
         -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
         -- Details for SpecifiedECDomain can be found in [X9.62].
         -- Any future additions to this CHOICE should be coordinated
         -- with ANSI X9.

     The fields in ECParameters have the following meanings:

        o namedCurve identifies all the required values for a particular
          set of elliptic curve domain parameters to be represented by an
          object identifier.  This choice MUST be supported.  See Section
          2.1.1.1.

        o implicitCurve allows the elliptic curve domain parameters to be
          inherited.  This choice MUST NOT be used.

        o specifiedCurve, which is of type SpecifiedECDomain type (defined
          in [X9.62]), allows all of the elliptic curve domain parameters
          to be explicitly specified.  This choice MUST NOT be used.  See
          Section 5, "ASN.1 Considerations".

     The addition of any new choices in ECParameters needs to be
     coordinated with ANSI X9.

     The AlgorithmIdentifier within SubjectPublicKeyInfo is the only place
     within a certificate where the elliptic curve domain parameters may
     be located.  If the elliptic curve domain parameters are not present,
     then clients MUST reject the certificate.
-/
/-- ECParameters that are a namedCurve OID (RFC 5480 Section 2.1.1) naming a
curve outside the scope. -/
def OtherNamedCurve (params : Option Node) : Prop :=
  ∃ p o, params = some p ∧ OidNode p o ∧ ∀ c : Curve, o ≠ c.oid

/- RFC text (verbatim):
RFC 5480 2.1.1:
  2.1.1.  Unrestricted Algorithm Identifier and Parameters

     The "unrestricted" algorithm identifier is:

       id-ecPublicKey OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

     The public key (ECPoint) syntax is described in Section 2.2.

     The parameter for id-ecPublicKey is as follows and MUST always be
     present:

       ECParameters ::= CHOICE {
         namedCurve         OBJECT IDENTIFIER
         -- implicitCurve   NULL
         -- specifiedCurve  SpecifiedECDomain
       }
         -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
         -- Details for SpecifiedECDomain can be found in [X9.62].
         -- Any future additions to this CHOICE should be coordinated
         -- with ANSI X9.

     The fields in ECParameters have the following meanings:

        o namedCurve identifies all the required values for a particular
          set of elliptic curve domain parameters to be represented by an
          object identifier.  This choice MUST be supported.  See Section
          2.1.1.1.

        o implicitCurve allows the elliptic curve domain parameters to be
          inherited.  This choice MUST NOT be used.

        o specifiedCurve, which is of type SpecifiedECDomain type (defined
          in [X9.62]), allows all of the elliptic curve domain parameters
          to be explicitly specified.  This choice MUST NOT be used.  See
          Section 5, "ASN.1 Considerations".

     The addition of any new choices in ECParameters needs to be
     coordinated with ANSI X9.

     The AlgorithmIdentifier within SubjectPublicKeyInfo is the only place
     within a certificate where the elliptic curve domain parameters may
     be located.  If the elliptic curve domain parameters are not present,
     then clients MUST reject the certificate.
-/
/-- ECParameters that are a namedCurve OID, any curve. -/
def NamedCurveParams (params : Option Node) : Prop := ∃ p o, params = some p ∧ OidNode p o

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
/-- Two ECParameters that name different curves. -/
def NamedCurvesDiffer (a b : Option Node) : Prop :=
  ∃ p q o o', a = some p ∧ b = some q ∧ OidNode p o ∧ OidNode q o' ∧ o ≠ o'

/- RFC text (verbatim):
RFC 8410 3:
  3.  Curve25519 and Curve448 Algorithm Identifiers

     Certificates conforming to [RFC5280] can convey a public key for any
     public key algorithm.  The certificate indicates the algorithm
     through an algorithm identifier.  An algorithm identifier consists of
     an OID and optional parameters.

     The AlgorithmIdentifier type, which is included for convenience, is
     defined as follows:

     AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm   OBJECT IDENTIFIER,
         parameters  ANY DEFINED BY algorithm OPTIONAL
     }

     The fields in AlgorithmIdentifier have the following meanings:

     o  algorithm identifies the cryptographic algorithm with an object
        identifier.  Four such OIDs are defined below.

     o  parameters, which are optional, are the associated parameters for
        the algorithm identifier in the algorithm field.

     In this document, we define four new OIDs for identifying the
     different curve/algorithm pairs: the curves being curve25519 and
     curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
     all of the OIDs, the parameters MUST be absent.

     It is possible to find systems that require the parameters to be
     present.  This can be due to either a defect in the original 1997
     syntax or a programming error where developers never got input where
     this was not true.  The optimal solution is to fix these systems;
     where this is not possible, the problem needs to be restricted to
     that subsystem and not propagated to the Internet.

     The same algorithm identifiers are used for identifying a public key,
     a private key, and a signature (for the two EdDSA related OIDs).
     Additional encoding information is provided below for each of these
     locations.

     id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
     id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
     id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
     id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- The four algorithms of RFC 8410. -/
inductive CurveAlg
  | x25519
  | x448
  | ed25519
  | ed448
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8410 7:
  7.  Private Key Format

     "Asymmetric Key Packages" [RFC5958] describes how to encode a private
     key in a structure that both identifies what algorithm the private
     key is for and allows for the public key and additional attributes
     about the key to be included as well.  For illustration, the ASN.1
     structure OneAsymmetricKey is replicated below.  The algorithm-
     specific details of how a private key is encoded are left for the
     document describing the algorithm itself.

     OneAsymmetricKey ::= SEQUENCE {
        version Version,
        privateKeyAlgorithm PrivateKeyAlgorithmIdentifier,
        privateKey PrivateKey,
        attributes [0] IMPLICIT Attributes OPTIONAL,
        ...,
        [[2: publicKey [1] IMPLICIT PublicKey OPTIONAL ]],
        ...
     }

     PrivateKey ::= OCTET STRING

     PublicKey ::= BIT STRING

     For the keys defined in this document, the private key is always an
     opaque byte sequence.  The ASN.1 type CurvePrivateKey is defined in
     this document to hold the byte sequence.  Thus, when encoding a
     OneAsymmetricKey object, the private key is wrapped in a
     CurvePrivateKey object and wrapped by the OCTET STRING of the
     "privateKey" field.

     CurvePrivateKey ::= OCTET STRING

     To encode an EdDSA, X25519, or X448 private key, the "privateKey"
     field will hold the encoded private key.  The "privateKeyAlgorithm"
     field uses the AlgorithmIdentifier structure.  The structure is
     encoded as defined above.  If present, the "publicKey" field will
     hold the encoded key as defined in [RFC7748] and [RFC8032].

     The following is an example of a private key encoded using the
     textual encoding defined in [RFC7468].

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The following example, in addition to encoding the private key, has
     an attribute included as well as the public key.  As with the prior
     example, the textual encoding defined in [RFC7468] is used.

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY------

     NOTE: There exist some private key import functions that have not
     picked up the new ASN.1 structure OneAsymmetricKey that is defined in
     [RFC7748].  This means that they will not accept a private key
     structure that contains the public key field.  This means a balancing
     act needs to be done between being able to do a consistency check on
     the key pair and widest ability to import the key.
-/
/-- Private key length in octets: RFC 7748 Sections 5 and 6 (X25519 32,
X448 56), RFC 8032 Sections 5.1.5 and 5.2.5 (Ed25519 32, Ed448 57); RFC 8410
Section 7 points to these documents for the encoded key. -/
def CurveAlg.keyLength : CurveAlg → Nat
  | .x25519 => 32
  | .x448 => 56
  | .ed25519 => 32
  | .ed448 => 57

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase

RFC 8032 5.1.5:
  5.1.5.  Key Generation

     The private key is 32 octets (256 bits, corresponding to b) of
     cryptographically secure random data.  See [RFC4086] for a discussion
     about randomness.

     The 32-byte public key is generated by the following steps.

     1.  Hash the 32-byte private key using SHA-512, storing the digest in
         a 64-octet large buffer, denoted h.  Only the lower 32 bytes are
         used for generating the public key.

     2.  Prune the buffer: The lowest three bits of the first octet are
         cleared, the highest bit of the last octet is cleared, and the
         second highest bit of the last octet is set.

     3.  Interpret the buffer as the little-endian integer, forming a
         secret scalar s.  Perform a fixed-base scalar multiplication
         [s]B.

     4.  The public key A is the encoding of the point [s]B.  First,
         encode the y-coordinate (in the range 0 <= y < p) as a little-
         endian string of 32 octets.  The most significant bit of the
         final octet is always zero.  To form the encoding of the point
         [s]B, copy the least significant bit of the x coordinate to the
         most significant bit of the final octet.  The result is the
         public key.

RFC 8032 5.2.5:
  5.2.5.  Key Generation

     The private key is 57 octets (456 bits, corresponding to b) of
     cryptographically secure random data.  See [RFC4086] for a discussion
     about randomness.

     The 57-byte public key is generated by the following steps:

     1.  Hash the 57-byte private key using SHAKE256(x, 114), storing the
         digest in a 114-octet large buffer, denoted h.  Only the lower 57
         bytes are used for generating the public key.

     2.  Prune the buffer: The two least significant bits of the first
         octet are cleared, all eight bits the last octet are cleared, and
         the highest bit of the second to last octet is set.

     3.  Interpret the buffer as the little-endian integer, forming a
         secret scalar s.  Perform a known-base-point scalar
         multiplication [s]B.

     4.  The public key A is the encoding of the point [s]B.  First encode
         the y-coordinate (in the range 0 <= y < p) as a little-endian
         string of 57 octets.  The most significant bit of the final octet
         is always zero.  To form the encoding of the point [s]B, copy the
         least significant bit of the x coordinate to the most significant
         bit of the final octet.  The result is the public key.
-/
/-- Public key length in octets: RFC 7748 Sections 5 and 6 (32, 56),
RFC 8032 Sections 5.1.5 and 5.2.5 (32, 57). -/
def CurveAlg.publicKeyLength : CurveAlg → Nat
  | .x25519 => 32
  | .x448 => 56
  | .ed25519 => 32
  | .ed448 => 57

/- States no RFC rule: the algorithm families of this spec, by OID; each OID is quoted on its own definition. -/
inductive AlgClass
  | rsa
  | rsaPss
  | ec (a : EcAlg)
  | curve (a : CurveAlg)
  | unknown
  deriving DecidableEq

/- States no RFC rule: sorts an algorithm OID into its family; each OID is quoted on its own definition. -/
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

/- States no RFC rule: one error code per rule; the RFCs define no error codes. -/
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

/- States no RFC rule: combines the MUST rules of an encoding layer; the rules are quoted where they are stated. -/
/-- The rules of an encoding layer: input that is no TLV encoding gives
`.tlv`, a tree that is not the type gives `.asn1`, and a parsed value gives
the codes its own rules give. -/
def LayerMust {α : Type} (r : Rules) (shape : Node → α → Prop) (rules : α → Error → Prop)
    (bytes : Bytes) (e : Error) : Prop :=
  (e = .tlv ∧ ¬ ∃ t, NodeEncodes r t bytes) ∨
  (e = .asn1 ∧ (∃ t, NodeEncodes r t bytes) ∧ ¬ ∃ t a, NodeEncodes r t bytes ∧ shape t a) ∨
  (∃ t a, NodeEncodes r t bytes ∧ shape t a ∧ rules a e)

/- States no RFC rule: combines the checks a decoder may make; the rules are quoted where they are stated. -/
/-- The same for the checks a decoder may make: they apply to a parsed
value. -/
def LayerMay {α : Type} (r : Rules) (shape : Node → α → Prop) (rules : α → Error → Prop)
    (bytes : Bytes) (e : Error) : Prop :=
  ∃ t a, NodeEncodes r t bytes ∧ shape t a ∧ rules a e

/-! ## 6. Key mathematics -/

/- RFC text (verbatim):
RFC 6234 3:
  3.  Operations on Words

     The following logical operators will be applied to words in all four
     hash operations specified herein.  SHA-224 and SHA-256 operate on
     32-bit words while SHA-384 and SHA-512 operate on 64-bit words.

     In the operations below, x<<n is obtained as follows: discard the
     leftmost n bits of x and then pad the result with n zeroed bits on
     the right (the result will still be the same number of bits).
     Similarly, x>>n is obtained as follows: discard the rightmost n bits
     of x and then prepend the result with n zeroed bits on the left (the
     result will still be the same number of bits).

     a. Bitwise logical word operations

           X AND Y  =  bitwise logical "and" of  X and Y.

           X OR Y   =  bitwise logical "inclusive-or" of X and Y.

           X XOR Y  =  bitwise logical "exclusive-or" of X and Y.

           NOT X    =  bitwise logical "complement" of X.

           Example:
                    01101100101110011101001001111011
              XOR   01100101110000010110100110110111
                    --------------------------------
                =   00001001011110001011101111001100

     b. The operation X + Y is defined as follows: words X and Y represent
        w-bit integers x and y, where 0 <= x < 2^w and 0 <= y < 2^w.  For
        positive integers n and m, let

           n mod m

        be the remainder upon dividing n by m.  Compute

           z  =  (x + y) mod 2^w.

        Then 0 <= z < 2^w.  Convert z to a word, Z, and define Z = X + Y.

     c. The right shift operation SHR^n(x), where x is a w-bit word and n
        is an integer with 0 <= n < w, is defined by

           SHR^n(x) = x>>n

     d. The rotate right (circular right shift) operation ROTR^n(x), where
        x is a w-bit word and n is an integer with 0 <= n < w, is defined
        by

           ROTR^n(x) = (x>>n) OR (x<<(w-n))

     e. The rotate left (circular left shift) operation ROTL^n(x), where x
        is a w-bit word and n is an integer with 0 <= n < w, is defined by

           ROTL^n(X) = (x<<n) OR (x>>(w-n))

        Note the following equivalence relationships, where w is fixed in
        each relationship:

           ROTL^n(x) = ROTR^(w-n)(x)

           ROTR^n(x) = ROTL^(w-n)(x)
-/
/-- RFC 6234 Sections 3 and 6.4: rotation of a 64-bit word. -/
def rotr64 (x n : Nat) : Nat := (x / 2 ^ n + x * 2 ^ (64 - n)) % 2 ^ 64

/- RFC text (verbatim):
RFC 6234 5.2:
  5.2.  SHA-384 and SHA-512

     SHA-384 and SHA-512 each use six logical functions, where each
     function operates on 64-bit words, which are represented as x, y, and
     z.  The result of each function is a new 64-bit word.

        CH( x, y, z) = (x AND y) XOR ( (NOT x) AND z)

        MAJ( x, y, z) = (x AND y) XOR (x AND z) XOR (y AND z)

        BSIG0(x) = ROTR^28(x) XOR ROTR^34(x) XOR ROTR^39(x)

        BSIG1(x) = ROTR^14(x) XOR ROTR^18(x) XOR ROTR^41(x)

        SSIG0(x) = ROTR^1(x) XOR ROTR^8(x) XOR SHR^7(x)

        SSIG1(x) = ROTR^19(x) XOR ROTR^61(x) XOR SHR^6(x)

     SHA-384 and SHA-512 use the same sequence of eighty constant 64-bit
     words, K0, K1, ... K79.  These words represent the first 64 bits of
     the fractional parts of the cube roots of the first eighty prime
     numbers.  In hex, these constant words are as follows (from left to
     right):

     428a2f98d728ae22 7137449123ef65cd b5c0fbcfec4d3b2f e9b5dba58189dbbc
     3956c25bf348b538 59f111f1b605d019 923f82a4af194f9b ab1c5ed5da6d8118
     d807aa98a3030242 12835b0145706fbe 243185be4ee4b28c 550c7dc3d5ffb4e2
     72be5d74f27b896f 80deb1fe3b1696b1 9bdc06a725c71235 c19bf174cf692694
     e49b69c19ef14ad2 efbe4786384f25e3 0fc19dc68b8cd5b5 240ca1cc77ac9c65
     2de92c6f592b0275 4a7484aa6ea6e483 5cb0a9dcbd41fbd4 76f988da831153b5
     983e5152ee66dfab a831c66d2db43210 b00327c898fb213f bf597fc7beef0ee4
     c6e00bf33da88fc2 d5a79147930aa725 06ca6351e003826f 142929670a0e6e70
     27b70a8546d22ffc 2e1b21385c26c926 4d2c6dfc5ac42aed 53380d139d95b3df
     650a73548baf63de 766a0abb3c77b2a8 81c2c92e47edaee6 92722c851482353b
     a2bfe8a14cf10364 a81a664bbc423001 c24b8b70d0f89791 c76c51a30654be30
     d192e819d6ef5218 d69906245565a910 f40e35855771202a 106aa07032bbd1b8
     19a4c116b8d2d0c8 1e376c085141ab53 2748774cdf8eeb99 34b0bcb5e19b48a8
     391c0cb3c5c95a63 4ed8aa4ae3418acb 5b9cca4f7763e373 682e6ff3d6b2b8a3
     748f82ee5defb2fc 78a5636f43172f60 84c87814a1f0ab72 8cc702081a6439ec
     90befffa23631e28 a4506cebde82bde9 bef9a3f7b2c67915 c67178f2e372532b
     ca273eceea26619c d186b8c721c0c207 eada7dd6cde0eb1e f57d4f7fee6ed178
     06f067aa72176fba 0a637dc5a2c898a6 113f9804bef90dae 1b710b35131c471b
     28db77f523047d84 32caab7b40c72493 3c9ebe0a15c9bebc 431d67c49c100d4c
     4cc5d4becb3e42b6 597f299cfc657e2a 5fcb6fab3ad6faec 6c44198c4a475817
-/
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

/- RFC text (verbatim):
RFC 6234 6.3:
  6.3.  SHA-384 and SHA-512 Initialization

     For SHA-384, the initial hash value, H(0), consists of the following
     eight 64-bit words, in hex.  These words were obtained by taking the
     first 64 bits of the fractional parts of the square roots of the
     ninth through sixteenth prime numbers.

           H(0)0 = cbbb9d5dc1059ed8
           H(0)1 = 629a292a367cd507
           H(0)2 = 9159015a3070dd17
           H(0)3 = 152fecd8f70e5939
           H(0)4 = 67332667ffc00b31
           H(0)5 = 8eb44a8768581511
           H(0)6 = db0c2e0d64f98fa7
           H(0)7 = 47b5481dbefa4fa4

     For SHA-512, the initial hash value, H(0), consists of the following
     eight 64-bit words, in hex.  These words were obtained by taking the
     first 64 bits of the fractional parts of the square roots of the
     first eight prime numbers.

           H(0)0 = 6a09e667f3bcc908
           H(0)1 = bb67ae8584caa73b
           H(0)2 = 3c6ef372fe94f82b
           H(0)3 = a54ff53a5f1d36f1
           H(0)4 = 510e527fade682d1
           H(0)5 = 9b05688c2b3e6c1f
           H(0)6 = 1f83d9abfb41bd6b
           H(0)7 = 5be0cd19137e2179
-/
/-- RFC 6234 Section 6.3: SHA-512 initial chaining value. -/
def sha512Initial : List Nat := [0x6a09e667f3bcc908, 0xbb67ae8584caa73b,
  0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f,
  0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/- RFC text (verbatim):
RFC 8032 5.1.5:
  5.1.5.  Key Generation

     The private key is 32 octets (256 bits, corresponding to b) of
     cryptographically secure random data.  See [RFC4086] for a discussion
     about randomness.

     The 32-byte public key is generated by the following steps.

     1.  Hash the 32-byte private key using SHA-512, storing the digest in
         a 64-octet large buffer, denoted h.  Only the lower 32 bytes are
         used for generating the public key.

     2.  Prune the buffer: The lowest three bits of the first octet are
         cleared, the highest bit of the last octet is cleared, and the
         second highest bit of the last octet is set.

     3.  Interpret the buffer as the little-endian integer, forming a
         secret scalar s.  Perform a fixed-base scalar multiplication
         [s]B.

     4.  The public key A is the encoding of the point [s]B.  First,
         encode the y-coordinate (in the range 0 <= y < p) as a little-
         endian string of 32 octets.  The most significant bit of the
         final octet is always zero.  To form the encoding of the point
         [s]B, copy the least significant bit of the x coordinate to the
         most significant bit of the final octet.  The result is the
         public key.
-/
/-- RFC 8032 Section 5.1.5: SHA-512 of the 32-octet Ed25519 seed.
RFC 6234 Sections 4.2 and 6.4 give padding and compression. Only this
fixed input length is needed; other lengths are not private keys. -/
def ed25519KeyHash (seed : Bytes) : Bytes :=
  if seed.length ≠ 32 then [] else
  let block := seed ++ [0x80] ++ List.replicate 93 0 ++ [1, 0]
  let initialWords := (List.range 16).map (fun i => bigEndian ((block.drop (8 * i)).take 8))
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

/- States no RFC rule: Keccak round constants as printed in RFC 8032 Appendix A (sha3_transform); the Python library text is not quoted here. -/
/-- RFC 8032 Appendix B, sha3_transform: Keccak round constants. -/
def keccakConstants : List Nat := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/- States no RFC rule: Keccak round as printed in RFC 8032 Appendix A (sha3_transform); the Python library text is not quoted here. -/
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

/- RFC text (verbatim):
RFC 8032 5.2.5:
  5.2.5.  Key Generation

     The private key is 57 octets (456 bits, corresponding to b) of
     cryptographically secure random data.  See [RFC4086] for a discussion
     about randomness.

     The 57-byte public key is generated by the following steps:

     1.  Hash the 57-byte private key using SHAKE256(x, 114), storing the
         digest in a 114-octet large buffer, denoted h.  Only the lower 57
         bytes are used for generating the public key.

     2.  Prune the buffer: The two least significant bits of the first
         octet are cleared, all eight bits the last octet are cleared, and
         the highest bit of the second to last octet is set.

     3.  Interpret the buffer as the little-endian integer, forming a
         secret scalar s.  Perform a known-base-point scalar
         multiplication [s]B.

     4.  The public key A is the encoding of the point [s]B.  First encode
         the y-coordinate (in the range 0 <= y < p) as a little-endian
         string of 57 octets.  The most significant bit of the final octet
         is always zero.  To form the encoding of the point [s]B, copy the
         least significant bit of the x coordinate to the most significant
         bit of the final octet.  The result is the public key.
-/
/-- RFC 8032 Section 5.2.5 and Appendix B, shake256: 114 octets of
SHAKE256 for a 57-octet Ed448 seed. Both input and output fit one 136-octet
rate block, with domain byte 31 and the final padding bit. -/
def ed448KeyHash (seed : Bytes) : Bytes :=
  if seed.length ≠ 57 then [] else
  let block := seed ++ [31] ++ List.replicate 77 0 ++ [128]
  let initial := (List.range 25).map (fun i =>
    if i < 17 then bigEndian (((block.drop (8*i)).take 8).reverse) else 0)
  let final := keccakConstants.foldl keccakRound initial
  ((final.take 17).flatMap (fun w => (List.range 8).map (fun j => (w / 2^(8*j) % 256).toUInt8))).take 114

/- States no RFC rule: the key families whose mathematics is stated below. -/
/-- The key families whose mathematical meaning is defined below. -/
inductive KeyKind
  | ec (c : Curve)
  | curve (a : CurveAlg)

/- States no RFC rule: modular exponentiation. -/
/-- Modular exponentiation, by the ordinary binary expansion of the exponent. -/
def fieldPow (p x n : Nat) : Nat :=
  if h : n = 0 then 1 % p else
    let y := fieldPow p x (n / 2)
    let z := y * y % p
    if n % 2 = 0 then z else z * x % p
termination_by n
decreasing_by omega

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/
/-- Subtraction and inversion in a prime field. The inverse formula is
Fermat's identity, also specified in RFC 7748 Section 5 and RFC 8032. -/
def fieldSub (p x y : Nat) : Nat := (x % p + p - y % p) % p

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase

RFC 8032 5.1.1:
  5.1.1.  Modular Arithmetic

     For advice on how to implement arithmetic modulo p = 2^255 - 19
     efficiently and securely, see Curve25519 [CURVE25519].  For inversion
     modulo p, it is recommended to use the identity x^-1 = x^(p-2) (mod
     p).  Inverting zero should never happen, as it would require invalid
     input, which would have been detected before, or would be a
     calculation error.

     For point decoding or "decompression", square roots modulo p are
     needed.  They can be computed using the Tonelli-Shanks algorithm or
     the special case for p = 5 (mod 8).  To find a square root of a,
     first compute the candidate root x = a^((p+3)/8) (mod p).  Then there
     are three cases:

        x^2 = a (mod p).  Then x is a square root.

        x^2 = -a (mod p).  Then 2^((p-1)/4) * x is a square root.

        a is not a square modulo p.
-/
def fieldInv (p x : Nat) : Nat := fieldPow p x (p - 2)

/- RFC text (verbatim):
SEC 1 2.3.7:
  2.3.7     Integer-to-Octet-String Conversion

  Integers should be converted to octet strings as described in this section. Informally the idea is to
  represent the integer in binary then convert the resulting bit string to an octet string. Formally
  the conversion routine is specified as follows:
  Input: A non-negative integer x together with the desired length mlen of the octet string. It must
  be the case that:
                                           28(mlen) > x.

  Output: An octet string M of length mlen octets.
  Actions: Convert x = xmlen−1 28(mlen−1) + xmlen−2 28(mlen−2) + · · · + x1 28 + x0 represented in base
  28 = 256 to an octet string M = M0 M1 . . . Mmlen−1 as follows:

     1. For 0 ≤ i ≤ mlen − 1, set:
                                                   Mi = xmlen−1−i .

     2. Output M .

  §2 Mathematical Foundations                                                                   Page 13 of 138
  2.3 Data Types and Conversions                                                          SEC 1 Ver. 2.0

RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/
/-- Fixed-width unsigned integers, SEC 1 Section 2.3.7 and RFC 7748 Section 5. -/
def natBytesBE (size n : Nat) : Bytes :=
  (List.range size).reverse.map (fun i => (n / 256 ^ i % 256).toUInt8)

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
-/
def natBytesLE (size n : Nat) : Bytes := (natBytesBE size n).reverse

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
-/
def littleEndianValue (b : Bytes) : Nat := bigEndian b.reverse

/- RFC text (verbatim):
SEC 2 2.4.2:
  2.4.2    Recommended Parameters secp256r1

  The verifiably random elliptic curve domain parameters over Fp secp256r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  §2 Recommended Elliptic Curve Domain Parameters over Fp                               Page 9 of 33
  2.5 Recommended 384-bit Elliptic Curve Domain Parameters over Fp          SEC 2 (Draft) Ver. 2.0

          p = FFFFFFFF 00000001 00000000 00000000 00000000 FFFFFFFF FFFFFFFF
                FFFFFFFF
            = 2224 (232 − 1) + 2192 + 296 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

          a = FFFFFFFF 00000001 00000000 00000000 00000000 FFFFFFFF FFFFFFFF
                FFFFFFFC
          b = 5AC635D8 AA3A93E7 B3EBBD55 769886BC 651D06B0 CC53B0F6 3BCE3C3E
                27D2604B
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

          S = C49D3608 86E70493 6A6678E1 139D26B7 819F7E90
  The base point G in compressed form is:

          G =           03 6B17D1F2 E12C4247 F8BCE6E5 63A440F2 77037D81 2DEB33A0
                  F4A13945 D898C296
  and in uncompressed form is:

          G =           04 6B17D1F2 E12C4247 F8BCE6E5 63A440F2 77037D81 2DEB33A0
                  F4A13945 D898C296 4FE342E2 FE1A7F9B 8EE7EB4A 7C0F9E16 2BCE3357
                  6B315ECE CBB64068 37BF51F5
  Finally the order n of G and the cofactor are:

          n = FFFFFFFF 00000000 FFFFFFFF FFFFFFFF BCE6FAAD A7179E84 F3B9CAC2
                  FC632551
          h = 01

SEC 2 2.5.1:
  2.5.1    Recommended Parameters secp384r1

  The verifiably random elliptic curve domain parameters over Fp secp384r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  Page 10 of 33                       §2 Recommended Elliptic Curve Domain Parameters over Fp
  SEC 2 (Draft) Ver. 2.0    2.6 Recommended 521-bit Elliptic Curve Domain Parameters over Fp

          p = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                FFFFFFFE FFFFFFFF 00000000 00000000 FFFFFFFF
            = 2384 − 2128 − 296 + 232 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

          a = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                FFFFFFFE FFFFFFFF 00000000 00000000 FFFFFFFC
          b = B3312FA7 E23EE7E4 988E056B E3F82D19 181D9C6E FE814112 0314088F
                5013875A C656398D 8A2ED19D 2A85C8ED D3EC2AEF
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

          S = A335926A A319A27A 1D00896A 6773A482 7ACDAC73
  The base point G in compressed form is:

          G =         03 AA87CA22 BE8B0537 8EB1C71E F320AD74 6E1D3B62 8BA79B98
                59F741E0 82542A38 5502F25D BF55296C 3A545E38 72760AB7
  and in uncompressed form is:

          G =         04 AA87CA22 BE8B0537 8EB1C71E F320AD74 6E1D3B62 8BA79B98
                59F741E0 82542A38 5502F25D BF55296C 3A545E38 72760AB7 3617DE4A
                96262C6F 5D9E98BF 9292DC29 F8F41DBD 289A147C E9DA3113 B5F0B8C0
                0A60B1CE 1D7E819D 7A431D7C 90EA0E5F
  Finally the order n of G and the cofactor are:

          n = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF C7634D81
                F4372DDF 581A0DB2 48B0A77A ECEC196A CCC52973
          h =         01

SEC 2 2.6.1:
  2.6.1    Recommended Parameters secp521r1

  The verifiably random elliptic curve domain parameters over Fp secp521r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  §2 Recommended Elliptic Curve Domain Parameters over Fp                           Page 11 of 33
  2.6 Recommended 521-bit Elliptic Curve Domain Parameters over Fp       SEC 2 (Draft) Ver. 2.0

        p =          01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF
           = 2521 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

        a =          01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFC
        b =          0051 953EB961 8E1C9A1F 929A21A0 B68540EE A2DA725B 99B315F3
               B8B48991 8EF109E1 56193951 EC7E937B 1652C0BD 3BB1BF07 3573DF88
               3D2C34F1 EF451FD4 6B503F00
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

        S = D09E8800 291CB853 96CC6717 393284AA A0DA64BA
  The base point G in compressed form is:

        G =         0200C6 858E06B7 0404E9CD 9E3ECB66 2395B442 9C648139 053FB521
                  F828AF60 6B4D3DBA A14B5E77 EFE75928 FE1DC127 A2FFA8DE 3348B3C1
                  856A429B F97E7E31 C2E5BD66
  and in uncompressed form is:

        G =             04 00C6858E 06B70404 E9CD9E3E CB662395 B4429C64 8139053F
                  B521F828 AF606B4D 3DBAA14B 5E77EFE7 5928FE1D C127A2FF A8DE3348
                  B3C1856A 429BF97E 7E31C2E5 BD660118 39296A78 9A3BC004 5C8A5FB4
                  2C7D1BD9 98F54449 579B4468 17AFBD17 273E662C 97EE7299 5EF42640
                  C550B901 3FAD0761 353C7086 A272C240 88BE9476 9FD16650
  Finally the order n of G and the cofactor are:

        n =           01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                  FFFFFFFF FFFFFFFA 51868783 BF2F966B 7FCC0148 F709A5D0 3BB5C9B8
                  899C47AE BB6FB71E 91386409
        h =             01

  Page 12 of 33                      §2 Recommended Elliptic Curve Domain Parameters over Fp
  SEC 2 (Draft) Ver. 2.0
-/
/-- Prime fields and curve coefficients from SEC 2 Sections 2.4.2, 2.5.1
and 2.6.1. All three short Weierstrass equations have coefficient a = -3. -/
def Curve.fieldPrime : Curve → Nat
  | .p256 => 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
  | .p384 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff
  | .p521 => 2 ^ 521 - 1

/- RFC text (verbatim):
SEC 2 2.4:
  2.4     Recommended 256-bit Elliptic Curve Domain Parameters over Fp
  This section specifies the two recommended 256-bit elliptic curve domain parameters over Fp in
  this document: parameters secp256k1 associated with a Koblitz curve, and verifiably random
  parameters secp256r1.
  Section 2.4.1 specifies the elliptic curve domain parameters secp256k1, and Section 2.4.2 specifies
  the elliptic curve domain parameters secp256r1.
-/
def Curve.coefficientB : Curve → Nat
  | .p256 => 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  | .p384 => 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
  | .p521 => 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00

/- RFC text (verbatim):
SEC 2 2.4.2:
  2.4.2    Recommended Parameters secp256r1

  The verifiably random elliptic curve domain parameters over Fp secp256r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  §2 Recommended Elliptic Curve Domain Parameters over Fp                               Page 9 of 33
  2.5 Recommended 384-bit Elliptic Curve Domain Parameters over Fp          SEC 2 (Draft) Ver. 2.0

          p = FFFFFFFF 00000001 00000000 00000000 00000000 FFFFFFFF FFFFFFFF
                FFFFFFFF
            = 2224 (232 − 1) + 2192 + 296 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

          a = FFFFFFFF 00000001 00000000 00000000 00000000 FFFFFFFF FFFFFFFF
                FFFFFFFC
          b = 5AC635D8 AA3A93E7 B3EBBD55 769886BC 651D06B0 CC53B0F6 3BCE3C3E
                27D2604B
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

          S = C49D3608 86E70493 6A6678E1 139D26B7 819F7E90
  The base point G in compressed form is:

          G =           03 6B17D1F2 E12C4247 F8BCE6E5 63A440F2 77037D81 2DEB33A0
                  F4A13945 D898C296
  and in uncompressed form is:

          G =           04 6B17D1F2 E12C4247 F8BCE6E5 63A440F2 77037D81 2DEB33A0
                  F4A13945 D898C296 4FE342E2 FE1A7F9B 8EE7EB4A 7C0F9E16 2BCE3357
                  6B315ECE CBB64068 37BF51F5
  Finally the order n of G and the cofactor are:

          n = FFFFFFFF 00000000 FFFFFFFF FFFFFFFF BCE6FAAD A7179E84 F3B9CAC2
                  FC632551
          h = 01

SEC 2 2.5.1:
  2.5.1    Recommended Parameters secp384r1

  The verifiably random elliptic curve domain parameters over Fp secp384r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  Page 10 of 33                       §2 Recommended Elliptic Curve Domain Parameters over Fp
  SEC 2 (Draft) Ver. 2.0    2.6 Recommended 521-bit Elliptic Curve Domain Parameters over Fp

          p = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                FFFFFFFE FFFFFFFF 00000000 00000000 FFFFFFFF
            = 2384 − 2128 − 296 + 232 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

          a = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                FFFFFFFE FFFFFFFF 00000000 00000000 FFFFFFFC
          b = B3312FA7 E23EE7E4 988E056B E3F82D19 181D9C6E FE814112 0314088F
                5013875A C656398D 8A2ED19D 2A85C8ED D3EC2AEF
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

          S = A335926A A319A27A 1D00896A 6773A482 7ACDAC73
  The base point G in compressed form is:

          G =         03 AA87CA22 BE8B0537 8EB1C71E F320AD74 6E1D3B62 8BA79B98
                59F741E0 82542A38 5502F25D BF55296C 3A545E38 72760AB7
  and in uncompressed form is:

          G =         04 AA87CA22 BE8B0537 8EB1C71E F320AD74 6E1D3B62 8BA79B98
                59F741E0 82542A38 5502F25D BF55296C 3A545E38 72760AB7 3617DE4A
                96262C6F 5D9E98BF 9292DC29 F8F41DBD 289A147C E9DA3113 B5F0B8C0
                0A60B1CE 1D7E819D 7A431D7C 90EA0E5F
  Finally the order n of G and the cofactor are:

          n = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF C7634D81
                F4372DDF 581A0DB2 48B0A77A ECEC196A CCC52973
          h =         01

SEC 2 2.6.1:
  2.6.1    Recommended Parameters secp521r1

  The verifiably random elliptic curve domain parameters over Fp secp521r1 are specified by the
  sextuple T = (p, a, b, G, n, h) where the finite field Fp is defined by:

  §2 Recommended Elliptic Curve Domain Parameters over Fp                           Page 11 of 33
  2.6 Recommended 521-bit Elliptic Curve Domain Parameters over Fp       SEC 2 (Draft) Ver. 2.0

        p =          01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF
           = 2521 − 1
  The curve E: y 2 = x3 + ax + b over Fp is defined by:

        a =          01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
               FFFFFFFF FFFFFFFF FFFFFFFC
        b =          0051 953EB961 8E1C9A1F 929A21A0 B68540EE A2DA725B 99B315F3
               B8B48991 8EF109E1 56193951 EC7E937B 1652C0BD 3BB1BF07 3573DF88
               3D2C34F1 EF451FD4 6B503F00
  E was chosen verifiably at random as specified in ANSI X9.62 [X9.62] from the seed:

        S = D09E8800 291CB853 96CC6717 393284AA A0DA64BA
  The base point G in compressed form is:

        G =         0200C6 858E06B7 0404E9CD 9E3ECB66 2395B442 9C648139 053FB521
                  F828AF60 6B4D3DBA A14B5E77 EFE75928 FE1DC127 A2FFA8DE 3348B3C1
                  856A429B F97E7E31 C2E5BD66
  and in uncompressed form is:

        G =             04 00C6858E 06B70404 E9CD9E3E CB662395 B4429C64 8139053F
                  B521F828 AF606B4D 3DBAA14B 5E77EFE7 5928FE1D C127A2FF A8DE3348
                  B3C1856A 429BF97E 7E31C2E5 BD660118 39296A78 9A3BC004 5C8A5FB4
                  2C7D1BD9 98F54449 579B4468 17AFBD17 273E662C 97EE7299 5EF42640
                  C550B901 3FAD0761 353C7086 A272C240 88BE9476 9FD16650
  Finally the order n of G and the cofactor are:

        n =           01FF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF
                  FFFFFFFF FFFFFFFA 51868783 BF2F966B 7FCC0148 F709A5D0 3BB5C9B8
                  899C47AE BB6FB71E 91386409
        h =             01

  Page 12 of 33                      §2 Recommended Elliptic Curve Domain Parameters over Fp
  SEC 2 (Draft) Ver. 2.0
-/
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

/- RFC text (verbatim):
SEC 1 2.2.1:
  2.2.1   Elliptic Curves over Fp

  Let Fp be a prime finite field so that p is an odd prime number, and let a, b ∈ Fp satisfy 4a3 +27b2 6≡ 0
  (mod p). Then an elliptic curve E(Fp ) over Fp defined by the parameters a, b ∈ Fp consists of the
  set of solutions or points P = (x, y) for x, y ∈ Fp to the equation:
                                       y 2 ≡ x3 + ax + b   (mod p)
  together with an extra point O called the point at infinity. The equation y 2 ≡ x3 +ax+b (mod p) is
  called the defining equation of E(Fp ). For a given point P = (xP , yP ), xP is called the x-coordinate
  of P , and yP is called the y-coordinate of P .
  The number of points on E(Fp ) is denoted by #E(Fp ). The Hasse Theorem states that:
                                       √                       √
                             p + 1 − 2 p ≤ #E(Fp ) ≤ p + 1 + 2 p.

  It is possible to define an addition rule to add points on E. The addition rule is specified as follows:

  Page 6 of 138                                                         §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                                     2.2 Elliptic Curves

    1. Rule to add the point at infinity to itself:

                                                   O + O = O.

    2. Rule to add the point at infinity to any other point:

                             (x, y) + O = O + (x, y) = (x, y) for all (x, y) ∈ E(Fp ).

    3. Rule to add two points with the same x-coordinates when the points are either distinct or
       have y-coordinate 0:

                                   (x, y) + (x, −y) = O for all (x, y) ∈ E(Fp )

          — i.e. the negative of the point (x, y) is −(x, y) = (x, −y).

    4. Rule to add two points with different x-coordinates: Let (x1 , y1 ) ∈ E(Fp ) and (x2 , y2 ) ∈ E(Fp )
       be two points such that x1 6= x2 . Then (x1 , y1 ) + (x2 , y2 ) = (x3 , y3 ), where:
                                                                                     y2 − y1
            x3 ≡ λ2 − x1 − x2 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                     x2 − x1

    5. Rule to add a point to itself (double a point): Let (x1 , y1 ) ∈ E(Fp ) be a point with y1 6= 0.
       Then (x1 , y1 ) + (x1 , y1 ) = (x3 , y3 ), where:

                                                                                  3x21 + a
              x3 ≡ λ2 − 2x1 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                    2y1

  The set of points on E(Fp ) forms a group under this addition rule. Furthermore the group is
  abelian — meaning that P1 + P2 = P2 + P1 for all points P1 , P2 ∈ E(Fp ). Notice that the addition
  rule can always be computed efficiently using simple field arithmetic.
  Cryptographic schemes based on ECC rely on scalar multiplication of elliptic curve points. Given
  an integer k and a point P ∈ E(Fp ), scalar multiplication is the process of adding P to itself
  k times. The result of this scalar multiplication is denoted kP . Scalar multiplication of elliptic
  curve points can be computed efficiently using the addition rule together with the double-and-add
  algorithm or one of its variants.
-/
/-- SEC 1 Section 2.2.1: the finite points on the curve. The three curves
have cofactor one, so these non-infinity points are in the base-point group. -/
def EcAffineValid (c : Curve) (q : Nat × Nat) : Prop :=
  let p := c.fieldPrime
  q.1 < p ∧ q.2 < p ∧
    q.2 ^ 2 % p = (q.1 ^ 3 + (p - 3) * q.1 + c.coefficientB) % p

/- RFC text (verbatim):
SEC 1 2.2.1:
  2.2.1   Elliptic Curves over Fp

  Let Fp be a prime finite field so that p is an odd prime number, and let a, b ∈ Fp satisfy 4a3 +27b2 6≡ 0
  (mod p). Then an elliptic curve E(Fp ) over Fp defined by the parameters a, b ∈ Fp consists of the
  set of solutions or points P = (x, y) for x, y ∈ Fp to the equation:
                                       y 2 ≡ x3 + ax + b   (mod p)
  together with an extra point O called the point at infinity. The equation y 2 ≡ x3 +ax+b (mod p) is
  called the defining equation of E(Fp ). For a given point P = (xP , yP ), xP is called the x-coordinate
  of P , and yP is called the y-coordinate of P .
  The number of points on E(Fp ) is denoted by #E(Fp ). The Hasse Theorem states that:
                                       √                       √
                             p + 1 − 2 p ≤ #E(Fp ) ≤ p + 1 + 2 p.

  It is possible to define an addition rule to add points on E. The addition rule is specified as follows:

  Page 6 of 138                                                         §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                                     2.2 Elliptic Curves

    1. Rule to add the point at infinity to itself:

                                                   O + O = O.

    2. Rule to add the point at infinity to any other point:

                             (x, y) + O = O + (x, y) = (x, y) for all (x, y) ∈ E(Fp ).

    3. Rule to add two points with the same x-coordinates when the points are either distinct or
       have y-coordinate 0:

                                   (x, y) + (x, −y) = O for all (x, y) ∈ E(Fp )

          — i.e. the negative of the point (x, y) is −(x, y) = (x, −y).

    4. Rule to add two points with different x-coordinates: Let (x1 , y1 ) ∈ E(Fp ) and (x2 , y2 ) ∈ E(Fp )
       be two points such that x1 6= x2 . Then (x1 , y1 ) + (x2 , y2 ) = (x3 , y3 ), where:
                                                                                     y2 − y1
            x3 ≡ λ2 − x1 − x2 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                     x2 − x1

    5. Rule to add a point to itself (double a point): Let (x1 , y1 ) ∈ E(Fp ) be a point with y1 6= 0.
       Then (x1 , y1 ) + (x1 , y1 ) = (x3 , y3 ), where:

                                                                                  3x21 + a
              x3 ≡ λ2 − 2x1 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                    2y1

  The set of points on E(Fp ) forms a group under this addition rule. Furthermore the group is
  abelian — meaning that P1 + P2 = P2 + P1 for all points P1 , P2 ∈ E(Fp ). Notice that the addition
  rule can always be computed efficiently using simple field arithmetic.
  Cryptographic schemes based on ECC rely on scalar multiplication of elliptic curve points. Given
  an integer k and a point P ∈ E(Fp ), scalar multiplication is the process of adding P to itself
  k times. The result of this scalar multiplication is denoted kP . Scalar multiplication of elliptic
  curve points can be computed efficiently using the addition rule together with the double-and-add
  algorithm or one of its variants.
-/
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

/- RFC text (verbatim):
SEC 1 2.2.1:
  2.2.1   Elliptic Curves over Fp

  Let Fp be a prime finite field so that p is an odd prime number, and let a, b ∈ Fp satisfy 4a3 +27b2 6≡ 0
  (mod p). Then an elliptic curve E(Fp ) over Fp defined by the parameters a, b ∈ Fp consists of the
  set of solutions or points P = (x, y) for x, y ∈ Fp to the equation:
                                       y 2 ≡ x3 + ax + b   (mod p)
  together with an extra point O called the point at infinity. The equation y 2 ≡ x3 +ax+b (mod p) is
  called the defining equation of E(Fp ). For a given point P = (xP , yP ), xP is called the x-coordinate
  of P , and yP is called the y-coordinate of P .
  The number of points on E(Fp ) is denoted by #E(Fp ). The Hasse Theorem states that:
                                       √                       √
                             p + 1 − 2 p ≤ #E(Fp ) ≤ p + 1 + 2 p.

  It is possible to define an addition rule to add points on E. The addition rule is specified as follows:

  Page 6 of 138                                                         §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                                     2.2 Elliptic Curves

    1. Rule to add the point at infinity to itself:

                                                   O + O = O.

    2. Rule to add the point at infinity to any other point:

                             (x, y) + O = O + (x, y) = (x, y) for all (x, y) ∈ E(Fp ).

    3. Rule to add two points with the same x-coordinates when the points are either distinct or
       have y-coordinate 0:

                                   (x, y) + (x, −y) = O for all (x, y) ∈ E(Fp )

          — i.e. the negative of the point (x, y) is −(x, y) = (x, −y).

    4. Rule to add two points with different x-coordinates: Let (x1 , y1 ) ∈ E(Fp ) and (x2 , y2 ) ∈ E(Fp )
       be two points such that x1 6= x2 . Then (x1 , y1 ) + (x2 , y2 ) = (x3 , y3 ), where:
                                                                                     y2 − y1
            x3 ≡ λ2 − x1 − x2 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                     x2 − x1

    5. Rule to add a point to itself (double a point): Let (x1 , y1 ) ∈ E(Fp ) be a point with y1 6= 0.
       Then (x1 , y1 ) + (x1 , y1 ) = (x3 , y3 ), where:

                                                                                  3x21 + a
              x3 ≡ λ2 − 2x1 (mod p), y3 ≡ λ(x1 − x3 ) − y1 (mod p), and λ ≡                (mod p).
                                                                                    2y1

  The set of points on E(Fp ) forms a group under this addition rule. Furthermore the group is
  abelian — meaning that P1 + P2 = P2 + P1 for all points P1 , P2 ∈ E(Fp ). Notice that the addition
  rule can always be computed efficiently using simple field arithmetic.
  Cryptographic schemes based on ECC rely on scalar multiplication of elliptic curve points. Given
  an integer k and a point P ∈ E(Fp ), scalar multiplication is the process of adding P to itself
  k times. The result of this scalar multiplication is denoted kP . Scalar multiplication of elliptic
  curve points can be computed efficiently using the addition rule together with the double-and-add
  algorithm or one of its variants.
-/
/-- Multiplication in the SEC 1 group, using the scalar's binary expansion. -/
def ecMul (c : Curve) (n : Nat) (q : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if h : n = 0 then none else
    let half := ecMul c (n / 2) q
    let twice := ecAdd c half half
    if n % 2 = 0 then twice else ecAdd c twice q
termination_by n
decreasing_by omega

/- RFC text (verbatim):
SEC 1 2.3.3:
  2.3.3     Elliptic-Curve-Point-to-Octet-String Conversion

  Elliptic curve points should be converted to octet strings as described in this section. Informally,
  if point compression is being used, the idea is that the compressed y-coordinate is placed in the
  leftmost octet of the octet string along with an indication that point compression is on, and the
  x-coordinate is placed in the remainder of the octet string; otherwise if point compression is off,
  the leftmost octet indicates that point compression is off, and the remainder of the octet string
  contains the x-coordinate followed by the y-coordinate. Formally the conversion routine is specified
  as follows:
  Setup: Decide whether or not to represent points using point compression.
  Input: A point P on an elliptic curve over Fq defined by the field elements a, b.
  Output: An octet string M of length mlen octets where mlen = 1 if P = O, mlen = d(log2 q)/8e+1
  if P 6= O and point compression is used, and mlen = 2d(log2 q)/8e + 1 if P 6= O and point
  compression is not used.
  Actions: Convert P to an octet string M = M0 M1 . . . Mmlen−1 as follows:

    1. If P = O, output M = 0016 .

    2. If P = (xP , yP ) 6= O and point compression is being used, proceed as follows:

          2.1. Convert the field element xP to an octet string X of length d(log2 q)/8e octets using the
               conversion routine specified in Section 2.3.5.
          2.2. Derive from yP a single bit ỹP as follows (this allows the y-coordinate to be represented
               compactly using a single bit):
            2.2.1. If q = p is an odd prime, set ỹP = yP (mod 2).
            2.2.2. If q = 2m , set ỹP = 0 if xP = 0, otherwise compute z = zm−1 xm−1 + · · · + z1 x + z0
                   such that z = yP x−1P and set ỹP = z0 .

  Page 10 of 138                                                           §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                      2.3 Data Types and Conversions

          2.3. Assign the value 0216 to the single octet Y if ỹP = 0, or the value 0316 if ỹP = 1.
          2.4. Output M = Y k X.

    3. If P = (xP , yP ) 6= O and point compression is not being used, proceed as follows:

          3.1. Convert the field element xP to an octet string X of length d(log2 q)/8e octets using the
               conversion routine specified in Section 2.3.5.
          3.2. Convert the field element yP to an octet string Y of length d(log2 q)/8e octets using the
               conversion routine specified in Section 2.3.5.
          3.3. Output M = 0416 k X k Y .

RFC 5480 2.2:
  2.2.  Subject Public Key

     The subjectPublicKey from SubjectPublicKeyInfo is the ECC public key.
     ECC public keys have the following syntax:

       ECPoint ::= OCTET STRING

     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.  The hybrid form of the ECC
     public key from [X9.62] MUST NOT be used.  As specified in [SEC1]:

        o The elliptic curve public key (a value of type ECPoint that is
          an OCTET STRING) is mapped to a subjectPublicKey (a value of
          type BIT STRING) as follows: the most significant bit of the
          OCTET STRING value becomes the most significant bit of the BIT
          STRING value, and so on; the least significant bit of the OCTET
          STRING becomes the least significant bit of the BIT STRING.
          Conversion routines are found in Sections 2.3.1 and 2.3.2 of
          [SEC1].

        o The first octet of the OCTET STRING indicates whether the key is
          compressed or uncompressed.  The uncompressed form is indicated
          by 0x04 and the compressed form is indicated by either 0x02 or
          0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
          any other value is included in the first octet.
-/
/-- SEC 1 Section 2.3.3 and RFC 5480 Section 2.2: either permitted encoding
of an affine point. Coordinates must already be field elements. -/
def EcPointEncoding (c : Curve) (q : Nat × Nat) (b : Bytes) : Prop :=
  q.1 < c.fieldPrime ∧ q.2 < c.fieldPrime ∧
    (b = [4] ++ natBytesBE c.fieldBytes q.1 ++ natBytesBE c.fieldBytes q.2 ∨
     b = [(2 + q.2 % 2).toUInt8] ++ natBytesBE c.fieldBytes q.1)

/- RFC text (verbatim):
SEC 1 2.3.4:
  2.3.4     Octet-String-to-Elliptic-Curve-Point Conversion

  Octet strings should be converted to elliptic curve points as described in this section. Informally
  the idea is that, if the octet string represents a compressed point, the compressed y-coordinate is
  recovered from the leftmost octet, the x-coordinate is recovered from the remainder of the octet
  string, and then the point compression process is reversed; otherwise the leftmost octet of the octet
  string is removed, the x-coordinate is recovered from the left half of the remaining octet string,
  and the y-coordinate is recovered from the right half of the remaining octet string. Formally the
  conversion routine is specified as follows:
  Input: An elliptic curve over Fq defined by the field elements a, b, and an octet string M which is
  either the single octet 0016 , an octet string of length mlen = d(log2 q)/8e + 1, or an octet string of
  length mlen = 2d(log2 q)/8e + 1.
  Output: An elliptic curve point P , or “invalid”.
  Actions: Convert M to an elliptic curve point P as follows:

    1. If M = 0016 , output P = O.

    2. If M has length d(log2 q)/8e + 1 octets, proceed as follows:

          2.1. Parse M = Y k X as a single octet Y followed by d(log2 q)/8e octets X.
          2.2. Convert X to a field element xP of Fq using the conversion routine specified in Sec-
               tion 2.3.6. Output “invalid” and stop if the routine outputs “invalid”.
          2.3. If Y = 0216 , set ỹP = 0, and if Y = 0316 , set ỹP = 1. Otherwise output “invalid” and
               stop.
          2.4. Derive from xP and ỹP an elliptic curve point P = (xP , yP ), where:
            2.4.1. If q = p is an odd prime, compute the field element α ≡ x3P + axP + b (mod p), and
                   compute a square root β of α modulo p. Output “invalid” and stop if there are
                   no square roots of α modulo p, otherwise set yP = β if β ≡ ỹP (mod 2), and set
                   yP = p − β if β 6≡ ỹP (mod 2).
                                                        m−1
            2.4.2. If q = 2m and xP = 0, output yP = b2      in F2m .

  §2 Mathematical Foundations                                                              Page 11 of 138
  2.3 Data Types and Conversions                                                              SEC 1 Ver. 2.0

            2.4.3. If q = 2m and xP 6= 0, compute the field element β = xP + a + bx−2      P in F2m , and
                                              m−1                                2
                   find an element z = zm−1 x     + · · · + z1 x + z0 such that z + z = β in F2m . Output
                   “invalid” and stop if no such z exists, otherwise set yP = xP z in F2m if z0 = ỹP ,
                   and set yP = xP (z + 1) in F2m if z0 6= ỹP .
          2.5. Output P = (xP , yP ).

     3. If M has length 2d(log2 q)/8e + 1 octets, proceed as follows:

          3.1. Parse M = W k X k Y as a single octet W followed by d(log2 q)/8e octets X followed by
               d(log2 q)/8e octets Y .
          3.2. Check that W = 0416 . If W 6= 0416 , output “invalid” and stop.
          3.3. Convert X to a field element xP of Fq using the conversion routine specified in Sec-
               tion 2.3.6. Output “invalid” and stop if the routine outputs “invalid”.
          3.4. Convert Y to a field element yP of Fq using the conversion routine specified in Sec-
               tion 2.3.6. Output “invalid” and stop if the routine outputs “invalid”.
          3.5. Check that P = (xP , yP ) satisfies the defining equation of the elliptic curve.
          3.6. Output P = (xP , yP ).

SEC 1 3.2.2.1:
  3.2.2.1   Elliptic Curve Public Key Validation Primitive
  The elliptic curve public key validation primitive should be used to check that an elliptic curve
  public key is valid as follows:
  Input: Valid elliptic curve domain parameters T = (p, a, b, G, n, h) or (m, f (x), a, b, G, n, h), and
  an elliptic curve public key Q = (xQ , yQ ) associated with T .
  Output: An indication of whether the elliptic curve public key is valid or not — either “valid” or
  “invalid”.
  Actions: Validate the elliptic curve public key as follows:

    1. Check that Q 6= O.

    2. If T represents elliptic curve domain parameters over Fp , check that xQ and yQ are integers
       in the interval [0, p − 1], and that:
                                         2
                                        yQ ≡ x3Q + axQ + b    (mod p).

    3. If T represents elliptic curve domain parameters over F2m , check that xQ and yQ are binary
       polynomials of degree at most m − 1, and that:
                                      2
                                     yQ + xQ yQ = x3Q + ax2Q + b in F2m .

    4. Check that nQ = O.

    5. If any of the checks fail, output “invalid”, otherwise output “valid”.

  Page 24 of 138                                                      §3 Cryptographic Components
  SEC 1 Ver. 2.0                                                           3.2 Elliptic Curve Key Pairs

  In the routine above, Steps 1, 2, and 3 check that Q is a point on E other than the point at infinity,
  and Step 4 checks that Q is a scalar multiple of G.
  In Step 4, it may not be necessary to compute the point nQ. For example, if h = 1, then nQ = O
  is implied by the checks in Steps 2 and 3, because this property holds for all points Q ∈ E. If
  h = 2 and T represents elliptic curve domain parameters over F2m , then it suffices to check that
  the trace of xQ is 1. Similar checks may be performed in other situations where h is small.
-/
def ecPointIsValid (c : Curve) (b : Bytes) : Prop :=
  ∃ q, EcAffineValid c q ∧ EcPointEncoding c q b

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/
/-- The primes and scalar pruning of RFC 7748 Section 5. RFC 8032 uses
the same pruning on the first part of the hashed secret. -/
def prime25519 : Nat := 2 ^ 255 - 19

/- RFC text (verbatim):
RFC 7748 4.2:
  4.2.  Curve448

     For the ~224-bit security level, the prime 2^448 - 2^224 - 1 is
     recommended for performance on a wide range of architectures.  This
     prime is congruent to 3 mod 4, and the derivation procedure in
     Appendix A results in the following Montgomery curve, called
     "curve448":

     p  2^448 - 2^224 - 1

     A  156326

     order  2^446 -
        0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d

     cofactor  4

     U(P)  5

     V(P)  355293926785568175264127502063783334808976399387714271831880898
        435169088786967410002932673765864550910142774147268105838985595290
        606362

     This curve is birationally equivalent to the Edwards curve x^2 + y^2
     = 1 + d*x^2*y^2 where:

     p  2^448 - 2^224 - 1

     d  611975850744529176160423220965553317543219696871016626328968936415
        087860042636474891785599283666020414768678979989378147065462815545
        017

     order  2^446 -
        0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d

     cofactor  4

     X(P)  345397493039729516374008604150537410266655260075183290216406970
        281645695073672344430481787759340633221708391583424041788924124567
        700732

     Y(P)  363419362147803445274661903944002267176820680343659030140745099
        590306164083365386343198191849338272965044442230921818680526749009
        182718

     The birational maps are:

       (u, v) = ((y-1)/(y+1), sqrt(156324)*u/x)
       (x, y) = (sqrt(156324)*u/v, (1+u)/(1-u))

     Both of those curves are also 4-isogenous to the following Edwards
     curve x^2 + y^2 = 1 + d*x^2*y^2, called "edwards448", where:

     p  2^448 - 2^224 - 1

     d  -39081

     order  2^446 -
        0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d

     cofactor  4

     X(P)  224580040295924300187604334099896036246789641632564134246125461
        686950415467406032909029192869357953282578032075146446173674602635
        247710

     Y(P)  298819210078481492676017930443930673437544040154080242095928241
        372331506189835876003536878655418784733982303233503462500531545062
        832660

     The 4-isogeny maps between the Montgomery curve and this Edwards
     curve are:

       (u, v) = (y^2/x^2, (2 - x^2 - y^2)*y/x^3)
       (x, y) = (4*v*(u^2 - 1)/(u^4 - 2*u^2 + 4*v^2 + 1),
                 -(u^5 - 2*u^3 - 4*u*v^2 + u)/
                 (u^5 - 2*u^2*v^2 - 2*u^3 - 2*v^2 + u))

     The curve edwards448 defined here is also called "Goldilocks" and is
     equal to the one defined in [goldilocks].
-/
def prime448 : Nat := 2 ^ 448 - 2 ^ 224 - 1

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
-/
def prune25519 (b : Bytes) : Nat :=
  2 ^ 254 + (littleEndianValue b % 2 ^ 254 / 8) * 8

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
-/
def prune448 (b : Bytes) : Nat :=
  2 ^ 447 + (littleEndianValue b % 2 ^ 447 / 4) * 4

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/
/-- Projective coordinates and the delayed swap in RFC 7748 Section 5. -/
structure MontgomeryState where
  x2 : Nat
  z2 : Nat
  x3 : Nat
  z3 : Nat
  swap : Bool

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/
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

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/
def montgomeryPublic (p a24 u bits scalar : Nat) : Nat :=
  let s := (List.range bits).reverse.foldl (montgomeryStep p a24 u scalar) ⟨1, 0, u, 1, false⟩
  let (x, z) := if s.swap then (s.x3, s.z3) else (s.x2, s.z2)
  x * fieldInv p z % p

/- RFC text (verbatim):
RFC 7748 6.1:
  6.1.  Curve25519

     The X25519 function can be used in an Elliptic Curve Diffie-Hellman
     (ECDH) protocol as follows:

     Alice generates 32 random bytes in a[0] to a[31] and transmits K_A =
     X25519(a, 9) to Bob, where 9 is the u-coordinate of the base point
     and is encoded as a byte with value 9, followed by 31 zero bytes.

     Bob similarly generates 32 random bytes in b[0] to b[31], computes
     K_B = X25519(b, 9), and transmits it to Alice.

     Using their generated values and the received input, Alice computes
     X25519(a, K_B) and Bob computes X25519(b, K_A).

     Both now share K = X25519(a, X25519(b, 9)) = X25519(b, X25519(a, 9))
     as a shared secret.  Both MAY check, without leaking extra
     information about the value of K, whether K is the all-zero value and
     abort if so (see below).  Alice and Bob can then use a key-derivation
     function that includes K, K_A, and K_B to derive a symmetric key.

     The check for the all-zero value results from the fact that the
     X25519 function produces that value if it operates on an input
     corresponding to a point with small order, where the order divides
     the cofactor of the curve (see Section 7).  The check may be
     performed by ORing all the bytes together and checking whether the
     result is zero, as this eliminates standard side-channels in software
     implementations.

     Test vector:

     Alice's private key, a:
       77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a
     Alice's public key, X25519(a, 9):
       8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a
     Bob's private key, b:
       5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb
     Bob's public key, X25519(b, 9):
       de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f
     Their shared secret, K:
       4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742

RFC 7748 6.2:
  6.2.  Curve448

     The X448 function can be used in an ECDH protocol very much like the
     X25519 function.

     If X448 is to be used, the only differences are that Alice and Bob
     generate 56 random bytes (not 32) and calculate K_A = X448(a, 5) or
     K_B = X448(b, 5), where 5 is the u-coordinate of the base point and
     is encoded as a byte with value 5, followed by 55 zero bytes.

     As with X25519, both sides MAY check, without leaking extra
     information about the value of K, whether the resulting shared K is
     the all-zero value and abort if so.

     Test vector:

     Alice's private key, a:
       9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28d
       d9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b
     Alice's public key, X448(a, 5):
       9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c
       22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0
     Bob's private key, b:
       1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d
       6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d
     Bob's public key, X448(b, 5):
       3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b430
       27d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609
     Their shared secret, K:
       07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282b
       b60c0b56fd2464c335543936521c24403085d59a449a5037514a879d
-/
/-- RFC 7748 Sections 6.1 and 6.2: public keys use the fixed u coordinates
nine and five, then the canonical little-endian output of the functions. -/
def x25519Public (priv : Bytes) : Bytes :=
  natBytesLE 32 (montgomeryPublic prime25519 121665 9 255 (prune25519 priv))

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/
def x448Public (priv : Bytes) : Bytes :=
  natBytesLE 56 (montgomeryPublic prime448 39081 5 448 (prune448 priv))

/- RFC text (verbatim):
RFC 8032 3:
  3.  EdDSA Algorithm

     EdDSA is a digital signature system with 11 parameters.

     The generic EdDSA digital signature system with its 11 input
     parameters is not intended to be implemented directly.  Choosing
     parameters is critical for secure and efficient operation.  Instead,
     you would implement a particular parameter choice for EdDSA (such as

     Ed25519 or Ed448), sometimes slightly generalized to achieve code
     reuse to cover Ed25519 and Ed448.

     Therefore, a precise explanation of the generic EdDSA is thus not
     particularly useful for implementers.  For background and
     completeness, a succinct description of the generic EdDSA algorithm
     is given here.

     The definition of some parameters, such as n and c, may help to
     explain some steps of the algorithm that are not intuitive.

     This description closely follows [EDDSA2].

     EdDSA has 11 parameters:

     1.   An odd prime power p.  EdDSA uses an elliptic curve over the
          finite field GF(p).

     2.   An integer b with 2^(b-1) > p.  EdDSA public keys have exactly b
          bits, and EdDSA signatures have exactly 2*b bits.  b is
          recommended to be a multiple of 8, so public key and signature
          lengths are an integral number of octets.

     3.   A (b-1)-bit encoding of elements of the finite field GF(p).

     4.   A cryptographic hash function H producing 2*b-bit output.
          Conservative hash functions (i.e., hash functions where it is
          infeasible to create collisions) are recommended and do not have
          much impact on the total cost of EdDSA.

     5.   An integer c that is 2 or 3.  Secret EdDSA scalars are multiples
          of 2^c.  The integer c is the base-2 logarithm of the so-called
          cofactor.

     6.   An integer n with c <= n < b.  Secret EdDSA scalars have exactly
          n + 1 bits, with the top bit (the 2^n position) always set and
          the bottom c bits always cleared.

     7.   A non-square element d of GF(p).  The usual recommendation is to
          take it as the value nearest to zero that gives an acceptable
          curve.

     8.   A non-zero square element a of GF(p).  The usual recommendation
          for best performance is a = -1 if p mod 4 = 1, and a = 1 if
          p mod 4 = 3.

     9.   An element B != (0,1) of the set E = { (x,y) is a member of
          GF(p) x GF(p) such that a * x^2 + y^2 = 1 + d * x^2 * y^2 }.

     10.  An odd prime L such that [L]B = 0 and 2^c * L = #E.  The number
          #E (the number of points on the curve) is part of the standard
          data provided for an elliptic curve E, or it can be computed as
          cofactor * order.

     11.  A "prehash" function PH.  PureEdDSA means EdDSA where PH is the
          identity function, i.e., PH(M) = M.  HashEdDSA means EdDSA where
          PH generates a short output, no matter how long the message is;
          for example, PH(M) = SHA-512(M).

     Points on the curve form a group under addition, (x3, y3) = (x1, y1)
     + (x2, y2), with the formulas

               x1 * y2 + x2 * y1                y1 * y2 - a * x1 * x2
     x3 = --------------------------,   y3 = ---------------------------
           1 + d * x1 * x2 * y1 * y2          1 - d * x1 * x2 * y1 * y2

     The neutral element in the group is (0,1).

     Unlike many other curves used for cryptographic applications, these
     formulas are "complete"; they are valid for all points on the curve,
     with no exceptions.  In particular, the denominators are non-zero for
     all input points.

     There are more efficient formulas, which are still complete, that use
     homogeneous coordinates to avoid the expensive modulo p inversions.
     See [Faster-ECC] and [Edwards-revisited].
-/
/-- The complete affine Edwards addition law, RFC 8032 Section 3. -/
def edwardsAdd (p a d : Nat) (left right : Nat × Nat) : Nat × Nat :=
  let (x, y) := left
  let (u, v) := right
  let t := d * x * u * y * v % p
  ((x * v + u * y) * fieldInv p (1 + t) % p,
    fieldSub p (y * v) (a * x * u) * fieldInv p (fieldSub p 1 t) % p)

/- RFC text (verbatim):
RFC 8032 5.1.4:
  5.1.4.  Point Addition

     For point addition, the following method is recommended.  A point
     (x,y) is represented in extended homogeneous coordinates (X, Y, Z,
     T), with x = X/Z, y = Y/Z, x * y = T/Z.

     The neutral point is (0,1), or equivalently in extended homogeneous
     coordinates (0, Z, Z, 0) for any non-zero Z.

     The following formulas for adding two points, (x3,y3) =
     (x1,y1)+(x2,y2), on twisted Edwards curves with a=-1, square a, and
     non-square d are described in Section 3.1 of [Edwards-revisited] and
     in [EFD-TWISTED-ADD].  They are complete, i.e., they work for any
     pair of valid input points.

                   A = (Y1-X1)*(Y2-X2)
                   B = (Y1+X1)*(Y2+X2)
                   C = T1*2*d*T2
                   D = Z1*2*Z2
                   E = B-A
                   F = D-C
                   G = D+C
                   H = B+A
                   X3 = E*F
                   Y3 = G*H
                   T3 = E*H
                   Z3 = F*G

     For point doubling, (x3,y3) = (x1,y1)+(x1,y1), one could just
     substitute equal points in the above (because of completeness, such
     substitution is valid) and observe that four multiplications turn
     into squares.  However, using the formulas described in Section 3.2
     of [Edwards-revisited] and in [EFD-TWISTED-DBL] saves a few smaller
     operations.

                   A = X1^2
                   B = Y1^2
                   C = 2*Z1^2
                   H = A+B
                   E = H-(X1+Y1)^2
                   G = A-B
                   F = C+G
                   X3 = E*F
                   Y3 = G*H
                   T3 = E*H
                   Z3 = F*G

RFC 8032 5.2.4:
  5.2.4.  Point Addition

     For point addition, the following method is recommended.  A point
     (x,y) is represented in projective coordinates (X, Y, Z), with
     x = X/Z, y = Y/Z.

     The neutral point is (0,1), or equivalently in projective coordinates
     (0, Z, Z) for any non-zero Z.

     The following formulas for adding two points, (x3,y3) =
     (x1,y1)+(x2,y2) on untwisted Edwards curve (i.e., a=1) with non-
     square d, are described in Section 4 of [Faster-ECC] and in
     [EFD-ADD].  They are complete, i.e., they work for any pair of valid
     input points.

                   A = Z1*Z2
                   B = A^2
                   C = X1*X2
                   D = Y1*Y2
                   E = d*C*D
                   F = B-E
                   G = B+E
                   H = (X1+Y1)*(X2+Y2)
                   X3 = A*F*(H-C-D)
                   Y3 = A*G*(D-C)
                   Z3 = F*G

     Again, similar to the other curve, doubling formulas can be obtained
     by substituting equal points, turning four multiplications into
     squares.  However, this is not even nearly optimal; the following
     formulas described in Section 4 of [Faster-ECC] and in [EFD-DBL] save
     multiple multiplications.

                   B = (X1+Y1)^2
                   C = X1^2
                   D = Y1^2
                   E = C+D
                   H = Z1^2
                   J = E-2*H
                   X3 = (B-E)*J
                   Y3 = E*(C-D)
                   Z3 = E*J
-/
def edwardsMul (p a d n : Nat) (q : Nat × Nat) : Nat × Nat :=
  if h : n = 0 then (0, 1) else
    let half := edwardsMul p a d (n / 2) q
    let twice := edwardsAdd p a d half half
    if n % 2 = 0 then twice else edwardsAdd p a d twice q
termination_by n
decreasing_by omega

/- RFC text (verbatim):
RFC 8032 5.1:
     +-----------+-------------------------------------------------------+
     | Parameter | Value                                                 |
     +-----------+-------------------------------------------------------+
     |     p     | p of edwards25519 in [RFC7748] (i.e., 2^255 - 19)     |
     |     b     | 256                                                   |
     |  encoding | 255-bit little-endian encoding of {0, 1, ..., p-1}    |
     |  of GF(p) |                                                       |
     |    H(x)   | SHA-512(dom2(phflag,context)||x) [RFC6234]            |
     |     c     | base 2 logarithm of cofactor of edwards25519 in       |
     |           | [RFC7748] (i.e., 3)                                   |
     |     n     | 254                                                   |
     |     d     | d of edwards25519 in [RFC7748] (i.e., -121665/121666  |
     |           | = 370957059346694393431380835087545651895421138798432 |
     |           | 19016388785533085940283555)                           |
     |     a     | -1                                                    |
     |     B     | (X(P),Y(P)) of edwards25519 in [RFC7748] (i.e., (1511 |
     |           | 22213495354007725011514095885315114540126930418572060 |
     |           | 46113283949847762202, 4631683569492647816942839400347 |
     |           | 5163141307993866256225615783033603165251855960))      |
     |     L     | order of edwards25519 in [RFC7748] (i.e.,             |
     |           | 2^252+27742317777372353535851937790883648493).        |
     |   PH(x)   | x (i.e., the identity function)                       |
     +-----------+-------------------------------------------------------+

                        Table 1: Parameters of Ed25519

     For Ed25519, dom2(f,c) is the empty string.  The phflag value is
     irrelevant.  The context (if present at all) MUST be empty.  This
     causes the scheme to be one and the same with the Ed25519 scheme
     published earlier.

     For Ed25519ctx, phflag=0.  The context input SHOULD NOT be empty.

     For Ed25519ph, phflag=1 and PH is SHA512 instead.  That is, the input
     is hashed using SHA-512 before signing with Ed25519.

     Value of context is set by the signer and verifier (maximum of 255
     octets; the default is empty string, except for Ed25519, which can't
     have context) and has to match octet by octet for verification to be
     successful.

     The curve used is equivalent to Curve25519 [CURVE25519], under a
     change of coordinates, which means that the difficulty of the
     discrete logarithm problem is the same as for Curve25519.

RFC 8032 5.2:
     |     b     | 456                                                   |
     |  encoding | 455-bit little-endian encoding of {0, 1, ..., p-1}    |
     |  of GF(p) |                                                       |
     |    H(x)   | SHAKE256(dom4(phflag,context)||x, 114)                |
     |   phflag  | 0                                                     |
     |     c     | base 2 logarithm of cofactor of edwards448 in         |
     |           | [RFC7748] (i.e., 2)                                   |
     |     n     | 447                                                   |
     |     d     | d of edwards448 in [RFC7748] (i.e., -39081)           |
     |     a     | 1                                                     |
     |     B     | (X(P),Y(P)) of edwards448 in [RFC7748] (i.e., (224580 |
     |           | 04029592430018760433409989603624678964163256413424612 |
     |           | 54616869504154674060329090291928693579532825780320751 |
     |           | 46446173674602635247710, 2988192100784814926760179304 |
     |           | 43930673437544040154080242095928241372331506189835876 |
     |           | 00353687865541878473398230323350346250053154506283266 |
     |           | 0))                                                   |
     |     L     | order of edwards448 in [RFC7748] (i.e., 2^446 - 13818 |
     |           | 06680989511535200738674851542688033669247488217860989 |
     |           | 4547503885).                                          |
     |   PH(x)   | x (i.e., the identity function)                       |
     +-----------+-------------------------------------------------------+

                         Table 2: Parameters of Ed448

     Ed448ph is the same but with PH being SHAKE256(x, 64) and phflag
     being 1, i.e., the input is hashed before signing with Ed448 with a
     hash constant modified.

     Value of context is set by signer and verifier (maximum of 255
     octets; the default is empty string) and has to match octet by octet
     for verification to be successful.

     The curve is equivalent to Ed448-Goldilocks under change of the
     basepoint, which preserves difficulty of the discrete logarithm.
-/
/-- RFC 8032 Tables 1 and 2: Edwards curve constants and base points. -/
def ed25519D : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

/- RFC text (verbatim):
RFC 8032 5.1:
     +-----------+-------------------------------------------------------+
     | Parameter | Value                                                 |
     +-----------+-------------------------------------------------------+
     |     p     | p of edwards25519 in [RFC7748] (i.e., 2^255 - 19)     |
     |     b     | 256                                                   |
     |  encoding | 255-bit little-endian encoding of {0, 1, ..., p-1}    |
     |  of GF(p) |                                                       |
     |    H(x)   | SHA-512(dom2(phflag,context)||x) [RFC6234]            |
     |     c     | base 2 logarithm of cofactor of edwards25519 in       |
     |           | [RFC7748] (i.e., 3)                                   |
     |     n     | 254                                                   |
     |     d     | d of edwards25519 in [RFC7748] (i.e., -121665/121666  |
     |           | = 370957059346694393431380835087545651895421138798432 |
     |           | 19016388785533085940283555)                           |
     |     a     | -1                                                    |
     |     B     | (X(P),Y(P)) of edwards25519 in [RFC7748] (i.e., (1511 |
     |           | 22213495354007725011514095885315114540126930418572060 |
     |           | 46113283949847762202, 4631683569492647816942839400347 |
     |           | 5163141307993866256225615783033603165251855960))      |
     |     L     | order of edwards25519 in [RFC7748] (i.e.,             |
     |           | 2^252+27742317777372353535851937790883648493).        |
     |   PH(x)   | x (i.e., the identity function)                       |
     +-----------+-------------------------------------------------------+

                        Table 1: Parameters of Ed25519

     For Ed25519, dom2(f,c) is the empty string.  The phflag value is
     irrelevant.  The context (if present at all) MUST be empty.  This
     causes the scheme to be one and the same with the Ed25519 scheme
     published earlier.

     For Ed25519ctx, phflag=0.  The context input SHOULD NOT be empty.

     For Ed25519ph, phflag=1 and PH is SHA512 instead.  That is, the input
     is hashed using SHA-512 before signing with Ed25519.

     Value of context is set by the signer and verifier (maximum of 255
     octets; the default is empty string, except for Ed25519, which can't
     have context) and has to match octet by octet for verification to be
     successful.

     The curve used is equivalent to Curve25519 [CURVE25519], under a
     change of coordinates, which means that the difficulty of the
     discrete logarithm problem is the same as for Curve25519.
-/
def ed25519Base : Nat × Nat :=
  (15112221349535400772501151409588531511454012693041857206046113283949847762202,
   46316835694926478169428394003475163141307993866256225615783033603165251855960)

/- RFC text (verbatim):
RFC 8032 5.2:
     |     b     | 456                                                   |
     |  encoding | 455-bit little-endian encoding of {0, 1, ..., p-1}    |
     |  of GF(p) |                                                       |
     |    H(x)   | SHAKE256(dom4(phflag,context)||x, 114)                |
     |   phflag  | 0                                                     |
     |     c     | base 2 logarithm of cofactor of edwards448 in         |
     |           | [RFC7748] (i.e., 2)                                   |
     |     n     | 447                                                   |
     |     d     | d of edwards448 in [RFC7748] (i.e., -39081)           |
     |     a     | 1                                                     |
     |     B     | (X(P),Y(P)) of edwards448 in [RFC7748] (i.e., (224580 |
     |           | 04029592430018760433409989603624678964163256413424612 |
     |           | 54616869504154674060329090291928693579532825780320751 |
     |           | 46446173674602635247710, 2988192100784814926760179304 |
     |           | 43930673437544040154080242095928241372331506189835876 |
     |           | 00353687865541878473398230323350346250053154506283266 |
     |           | 0))                                                   |
     |     L     | order of edwards448 in [RFC7748] (i.e., 2^446 - 13818 |
     |           | 06680989511535200738674851542688033669247488217860989 |
     |           | 4547503885).                                          |
     |   PH(x)   | x (i.e., the identity function)                       |
     +-----------+-------------------------------------------------------+

                         Table 2: Parameters of Ed448

     Ed448ph is the same but with PH being SHAKE256(x, 64) and phflag
     being 1, i.e., the input is hashed before signing with Ed448 with a
     hash constant modified.

     Value of context is set by signer and verifier (maximum of 255
     octets; the default is empty string) and has to match octet by octet
     for verification to be successful.

     The curve is equivalent to Ed448-Goldilocks under change of the
     basepoint, which preserves difficulty of the discrete logarithm.
-/
def ed448Base : Nat × Nat :=
  (224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
   298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660)

/- RFC text (verbatim):
RFC 8032 5.1.2:
  5.1.2.  Encoding

     All values are coded as octet strings, and integers are coded using
     little-endian convention, i.e., a 32-octet string h h[0],...h[31]
     represents the integer h[0] + 2^8 * h[1] + ... + 2^248 * h[31].

     A curve point (x,y), with coordinates in the range 0 <= x,y < p, is
     coded as follows.  First, encode the y-coordinate as a little-endian
     string of 32 octets.  The most significant bit of the final octet is
     always zero.  To form the encoding of the point, copy the least
     significant bit of the x-coordinate to the most significant bit of
     the final octet.

RFC 8032 5.2.2:
  5.2.2.  Encoding

     All values are coded as octet strings, and integers are coded using
     little-endian convention, i.e., a 57-octet string h h[0],...h[56]
     represents the integer h[0] + 2^8 * h[1] + ... + 2^448 * h[56].

     A curve point (x,y), with coordinates in the range 0 <= x,y < p, is
     coded as follows.  First, encode the y-coordinate as a little-endian
     string of 57 octets.  The final octet is always zero.  To form the
     encoding of the point, copy the least significant bit of the
     x-coordinate to the most significant bit of the final octet.
-/
/-- RFC 8032 Sections 5.1.2 and 5.2.2: y in little-endian form and the
parity of x in the most significant bit of the final octet. -/
def edwardsEncoding (size : Nat) (q : Nat × Nat) : Bytes :=
  natBytesLE size (q.2 + (q.1 % 2) * 2 ^ (8 * size - 1))

/- RFC text (verbatim):
RFC 8032 5.1.5:
  5.1.5.  Key Generation

     The private key is 32 octets (256 bits, corresponding to b) of
     cryptographically secure random data.  See [RFC4086] for a discussion
     about randomness.

     The 32-byte public key is generated by the following steps.

     1.  Hash the 32-byte private key using SHA-512, storing the digest in
         a 64-octet large buffer, denoted h.  Only the lower 32 bytes are
         used for generating the public key.

     2.  Prune the buffer: The lowest three bits of the first octet are
         cleared, the highest bit of the last octet is cleared, and the
         second highest bit of the last octet is set.

     3.  Interpret the buffer as the little-endian integer, forming a
         secret scalar s.  Perform a fixed-base scalar multiplication
         [s]B.

     4.  The public key A is the encoding of the point [s]B.  First,
         encode the y-coordinate (in the range 0 <= y < p) as a little-
         endian string of 32 octets.  The most significant bit of the
         final octet is always zero.  To form the encoding of the point
         [s]B, copy the least significant bit of the x coordinate to the
         most significant bit of the final octet.  The result is the
         public key.
-/
/-- RFC 8032 Sections 5.1.5 and 5.2.5: hash the seed, prune the low half,
multiply the specified base point, and encode it. -/
def ed25519Public (priv : Bytes) : Bytes :=
  edwardsEncoding 32
    (edwardsMul prime25519 (prime25519 - 1) ed25519D
      (prune25519 ((ed25519KeyHash priv).take 32)) ed25519Base)

/- RFC text (verbatim):
RFC 8032 5.2.5:
  5.2.5.  Key Generation

     The private key is 57 octets (456 bits, corresponding to b) of
     cryptographically secure random data.  See [RFC4086] for a discussion
     about randomness.

     The 57-byte public key is generated by the following steps:

     1.  Hash the 57-byte private key using SHAKE256(x, 114), storing the
         digest in a 114-octet large buffer, denoted h.  Only the lower 57
         bytes are used for generating the public key.

     2.  Prune the buffer: The two least significant bits of the first
         octet are cleared, all eight bits the last octet are cleared, and
         the highest bit of the second to last octet is set.

     3.  Interpret the buffer as the little-endian integer, forming a
         secret scalar s.  Perform a known-base-point scalar
         multiplication [s]B.

     4.  The public key A is the encoding of the point [s]B.  First encode
         the y-coordinate (in the range 0 <= y < p) as a little-endian
         string of 57 octets.  The most significant bit of the final octet
         is always zero.  To form the encoding of the point [s]B, copy the
         least significant bit of the x coordinate to the most significant
         bit of the final octet.  The result is the public key.
-/
def ed448Public (priv : Bytes) : Bytes :=
  edwardsEncoding 57
    (edwardsMul prime448 1 (prime448 - 39081)
      (prune448 ((ed448KeyHash priv).take 57)) ed448Base)

/- RFC text (verbatim):
SEC 1 3.2.1:
  3.2.1   Elliptic Curve Key Pair Generation Primitive

  Elliptic curve key pairs should be generated as follows:
  Input: Valid elliptic curve domain parameters T = (p, a, b, G, n, h) or (m, f (x), a, b, G, n, h).
  Output: An elliptic curve key pair (d, Q) associated with T .
  Actions: Generate an elliptic curve key pair as follows:

     1. Randomly or pseudorandomly select an integer d in the interval [1, n − 1].
     2. Compute Q = dG.
     3. Output (d, Q).

RFC 7748 6:
  6.  Diffie-Hellman

  6.1.  Curve25519

     The X25519 function can be used in an Elliptic Curve Diffie-Hellman
     (ECDH) protocol as follows:

     Alice generates 32 random bytes in a[0] to a[31] and transmits K_A =
     X25519(a, 9) to Bob, where 9 is the u-coordinate of the base point
     and is encoded as a byte with value 9, followed by 31 zero bytes.

     Bob similarly generates 32 random bytes in b[0] to b[31], computes
     K_B = X25519(b, 9), and transmits it to Alice.

     Using their generated values and the received input, Alice computes
     X25519(a, K_B) and Bob computes X25519(b, K_A).

     Both now share K = X25519(a, X25519(b, 9)) = X25519(b, X25519(a, 9))
     as a shared secret.  Both MAY check, without leaking extra
     information about the value of K, whether K is the all-zero value and
     abort if so (see below).  Alice and Bob can then use a key-derivation
     function that includes K, K_A, and K_B to derive a symmetric key.

     The check for the all-zero value results from the fact that the
     X25519 function produces that value if it operates on an input
     corresponding to a point with small order, where the order divides
     the cofactor of the curve (see Section 7).  The check may be
     performed by ORing all the bytes together and checking whether the
     result is zero, as this eliminates standard side-channels in software
     implementations.

     Test vector:

     Alice's private key, a:
       77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a
     Alice's public key, X25519(a, 9):
       8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a
     Bob's private key, b:
       5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb
     Bob's public key, X25519(b, 9):
       de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f
     Their shared secret, K:
       4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742

  6.2.  Curve448

     The X448 function can be used in an ECDH protocol very much like the
     X25519 function.

     If X448 is to be used, the only differences are that Alice and Bob
     generate 56 random bytes (not 32) and calculate K_A = X448(a, 5) or
     K_B = X448(b, 5), where 5 is the u-coordinate of the base point and
     is encoded as a byte with value 5, followed by 55 zero bytes.

     As with X25519, both sides MAY check, without leaking extra
     information about the value of K, whether the resulting shared K is
     the all-zero value and abort if so.

     Test vector:

     Alice's private key, a:
       9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28d
       d9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b
     Alice's public key, X448(a, 5):
       9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c
       22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0
     Bob's private key, b:
       1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d
       6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d
     Bob's public key, X448(b, 5):
       3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b430
       27d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609
     Their shared secret, K:
       07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282b
       b60c0b56fd2464c335543936521c24403085d59a449a5037514a879d
-/
/-- The public key belonging to the private key, from SEC 1 Section 3.2.1,
RFC 7748 Section 6, and RFC 8032 Sections 5.1.5 and 5.2.5. -/
def keyPairMatches : KeyKind → Bytes → Bytes → Prop
  | .ec c, priv, pub =>
      priv.length = c.privateKeyLength ∧ 1 ≤ bigEndian priv ∧ bigEndian priv < c.order ∧
      ∃ q, ecMul c (bigEndian priv) (some c.basePoint) = some q ∧ EcPointEncoding c q pub
  | .curve .x25519, priv, pub => priv.length = 32 ∧ pub.length = 32 ∧
      (littleEndianValue pub % 2 ^ 255) % prime25519 = littleEndianValue (x25519Public priv)
  | .curve .x448, priv, pub => priv.length = 56 ∧ pub.length = 56 ∧
      littleEndianValue pub % prime448 = littleEndianValue (x448Public priv)
  | .curve .ed25519, priv, pub => priv.length = 32 ∧ pub = ed25519Public priv
  | .curve .ed448, priv, pub => priv.length = 57 ∧ pub = ed448Public priv

/- States no RFC rule: an alternative presentation of the key mathematics must agree with the definitions above; states no rule of its own. -/
/-- An alternate presentation of the specified mathematics must prove that
its predicates have exactly the meanings above. It cannot choose which
keys or points count as valid. -/
structure KeyMath where
  pairMatches : KeyKind → Bytes → Bytes → Prop
  ecPointValid : Curve → Bytes → Prop
  pairMatches_spec : ∀ k priv pub, pairMatches k priv pub ↔ keyPairMatches k priv pub
  ecPointValid_spec : ∀ c pub, ecPointValid c pub ↔ ecPointIsValid c pub

/- States no RFC rule: the key mathematics of this spec as a KeyMath. -/
def standardKeyMath : KeyMath where
  pairMatches := keyPairMatches
  ecPointValid := ecPointIsValid
  pairMatches_spec := fun _ _ _ => Iff.rfl
  ecPointValid_spec := fun _ _ => Iff.rfl

/- RFC text (verbatim):
RFC 8017 3.1:
  3.1.  RSA Public Key

     For the purposes of this document, an RSA public key consists of two
     components:

           n        the RSA modulus, a positive integer
           e        the RSA public exponent, a positive integer

     In a valid RSA public key, the RSA modulus n is a product of u
     distinct odd primes r_i, i = 1, 2, ..., u, where u >= 2, and the RSA
     public exponent e is an integer between 3 and n - 1 satisfying
     GCD(e,\lambda(n)) = 1, where \lambda(n) = LCM(r_1 - 1, ..., r_u - 1).
     By convention, the first two primes r_1 and r_2 may also be denoted p
     and q, respectively.

     A recommended syntax for interchanging RSA public keys between
     implementations is given in Appendix A.1.1; an implementation's
     internal representation may differ.
-/
/-- λ(n) = LCM(r_1 - 1, ..., r_u - 1) (RFC 8017 Section 3.1). -/
def carmichael (ps : List Nat) : Nat := ps.foldr (fun p acc => Nat.lcm (p - 1) acc) 1

/- RFC text (verbatim):
RFC 8017 3.1:
  3.1.  RSA Public Key

     For the purposes of this document, an RSA public key consists of two
     components:

           n        the RSA modulus, a positive integer
           e        the RSA public exponent, a positive integer

     In a valid RSA public key, the RSA modulus n is a product of u
     distinct odd primes r_i, i = 1, 2, ..., u, where u >= 2, and the RSA
     public exponent e is an integer between 3 and n - 1 satisfying
     GCD(e,\lambda(n)) = 1, where \lambda(n) = LCM(r_1 - 1, ..., r_u - 1).
     By convention, the first two primes r_1 and r_2 may also be denoted p
     and q, respectively.

     A recommended syntax for interchanging RSA public keys between
     implementations is given in Appendix A.1.1; an implementation's
     internal representation may differ.
-/
/-- RFC 8017 Section 3.1: "the RSA modulus n is a product of u distinct odd
primes r_i, i = 1, 2, ..., u, where u >= 2, and the RSA public exponent e is
an integer between 3 and n - 1 satisfying GCD(e,\lambda(n)) = 1", where
λ(n) is the RFC's \lambda(n). -/
def RsaPublicMath (n e : Int) (ps : List Nat) : Prop :=
  2 ≤ ps.length ∧ ps.Nodup ∧ (∀ p ∈ ps, p.Prime ∧ p % 2 = 1) ∧ n = (ps.prod : Nat) ∧
  3 ≤ e ∧ e ≤ n - 1 ∧ Int.gcd e (carmichael ps) = 1

/- RFC text (verbatim):
RFC 8017 3.1:
  3.1.  RSA Public Key

     For the purposes of this document, an RSA public key consists of two
     components:

           n        the RSA modulus, a positive integer
           e        the RSA public exponent, a positive integer

     In a valid RSA public key, the RSA modulus n is a product of u
     distinct odd primes r_i, i = 1, 2, ..., u, where u >= 2, and the RSA
     public exponent e is an integer between 3 and n - 1 satisfying
     GCD(e,\lambda(n)) = 1, where \lambda(n) = LCM(r_1 - 1, ..., r_u - 1).
     By convention, the first two primes r_1 and r_2 may also be denoted p
     and q, respectively.

     A recommended syntax for interchanging RSA public keys between
     implementations is given in Appendix A.1.1; an implementation's
     internal representation may differ.
-/
def RsaPublicKey.MathValid (k : RsaPublicKey) : Prop :=
  ∃ ps, RsaPublicMath k.modulus k.publicExponent ps

/- RFC text (verbatim):
RFC 8017 A.1.2:
  A.1.2.  RSA Private Key Syntax

     An RSA private key should be represented with the ASN.1 type
     RSAPrivateKey:

           RSAPrivateKey ::= SEQUENCE {
               version           Version,
               modulus           INTEGER,  -- n
               publicExponent    INTEGER,  -- e
               privateExponent   INTEGER,  -- d
               prime1            INTEGER,  -- p
               prime2            INTEGER,  -- q
               exponent1         INTEGER,  -- d mod (p-1)
               exponent2         INTEGER,  -- d mod (q-1)
               coefficient       INTEGER,  -- (inverse of q) mod p
               otherPrimeInfos   OtherPrimeInfos OPTIONAL
           }

     The fields of type RSAPrivateKey have the following meanings:

     o  version is the version number, for compatibility with future
        revisions of this document.  It SHALL be 0 for this version of the
        document, unless multi-prime is used; in which case, it SHALL be
        1.

              Version ::= INTEGER { two-prime(0), multi(1) }
                 (CONSTRAINED BY
                 {-- version must be multi if otherPrimeInfos present --})

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.

     o  privateExponent is the RSA private exponent d.

     o  prime1 is the prime factor p of n.

     o  prime2 is the prime factor q of n.

     o  exponent1 is d mod (p - 1).

     o  exponent2 is d mod (q - 1).

     o  coefficient is the CRT coefficient q^(-1) mod p.

     o  otherPrimeInfos contains the information for the additional primes
        r_3, ..., r_u, in order.  It SHALL be omitted if version is 0 and
        SHALL contain at least one instance of OtherPrimeInfo if version
        is 1.

              OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo

              OtherPrimeInfo ::= SEQUENCE {
                  prime             INTEGER,  -- ri
                  exponent          INTEGER,  -- di
                  coefficient       INTEGER   -- ti
              }

     The fields of type OtherPrimeInfo have the following meanings:

     o  prime is a prime factor r_i of n, where i >= 3.

     o  exponent is d_i = d mod (r_i - 1).

     o  coefficient is the CRT coefficient t_i = (r_1 * r_2 * ... *
        r_(i-1))^(-1) mod r_i.

     Note: It is important to protect the RSA private key against both
     disclosure and modification.  Techniques for such protection are
     outside the scope of this document.  Methods for storing and
     distributing private keys and other cryptographic data are described
     in PKCS #12 and #15.
-/
/-- The primes r_1, ..., r_u of an RSAPrivateKey, in order (RFC 8017 A.1.2:
prime1, prime2, then otherPrimeInfos "in order"). -/
def RsaPrivateKey.primes (k : RsaPrivateKey) : List Int :=
  [k.prime1, k.prime2] ++ (k.otherPrimeInfos.getD []).map (·.prime)

/- RFC text (verbatim):
RFC 8017 3.2:
  3.2.  RSA Private Key

     For the purposes of this document, an RSA private key may have either
     of two representations.

     1.  The first representation consists of the pair (n, d), where the
         components have the following meanings:

              n       the RSA modulus, a positive integer
              d       the RSA private exponent, a positive integer

     2.  The second representation consists of a quintuple (p, q, dP, dQ,
         qInv) and a (possibly empty) sequence of triplets (r_i, d_i,
         t_i), i = 3, ..., u, one for each prime not in the quintuple,
         where the components have the following meanings:

              p      the first factor, a positive integer
              q      the second factor, a positive integer
              dP     the first factor's CRT exponent, a positive integer
              dQ     the second factor's CRT exponent, a positive integer
              qInv   the (first) CRT coefficient, a positive integer
              r_i    the i-th factor, a positive integer
              d_i    the i-th factor's CRT exponent, a positive integer
              t_i    the i-th factor's CRT coefficient, a positive integer

     In a valid RSA private key with the first representation, the RSA
     modulus n is the same as in the corresponding RSA public key and is
     the product of u distinct odd primes r_i, i = 1, 2, ..., u, where u
     >= 2.  The RSA private exponent d is a positive integer less than n
     satisfying

        e * d == 1 (mod \lambda(n)),

     where e is the corresponding RSA public exponent and \lambda(n) is
     defined as in Section 3.1.

     In a valid RSA private key with the second representation, the two
     factors p and q are the first two prime factors of the RSA modulus n
     (i.e., r_1 and r_2); the CRT exponents dP and dQ are positive
     integers less than p and q, respectively, satisfying

        e * dP == 1 (mod (p-1))

        e * dQ == 1 (mod (q-1)) ,

     and the CRT coefficient qInv is a positive integer less than p
     satisfying

        q * qInv == 1 (mod p).

     If u > 2, the representation will include one or more triplets (r_i,
     d_i, t_i), i = 3, ..., u.  The factors r_i are the additional prime
     factors of the RSA modulus n.  Each CRT exponent d_i (i = 3, ..., u)
     satisfies

        e * d_i == 1 (mod (r_i - 1)).

     Each CRT coefficient t_i (i = 3, ..., u) is a positive integer less
     than r_i satisfying

        R_i * t_i == 1 (mod r_i) ,

     where R_i = r_1 * r_2 * ... * r_(i-1).

     A recommended syntax for interchanging RSA private keys between
     implementations, which includes components from both representations,
     is given in Appendix A.1.2; an implementation's internal
     representation may differ.

     Notes:

     1.  The definition of the CRT coefficients here and the formulas that
         use them in the primitives in Section 5 generally follow Garner's
         algorithm [GARNER] (see also Algorithm 14.71 in [HANDBOOK]).
         However, for compatibility with the representations of RSA
         private keys in PKCS #1 v2.0 and previous versions, the roles of
         p and q are reversed compared to the rest of the primes.  Thus,
         the first CRT coefficient, qInv, is defined as the inverse of q
         mod p, rather than as the inverse of R_1 mod r_2, i.e., of
         p mod q.

     2.  Quisquater and Couvreur [FASTDEC] observed the benefit of
         applying the CRT to RSA operations.
-/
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

/- RFC text (verbatim):
RFC 8017 A.2.3:
  A.2.3.  RSASSA-PSS

     The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
     encryption scheme.

         id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

     RSASSA-PSS-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
         saltLength         [2] INTEGER            DEFAULT 20,
         trailerField       [3] TrailerField       DEFAULT trailerFieldBC
     }

     The fields of type RSASSA-PSS-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
        Appendix A.2.1).  The default hash function is SHA-1.

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
        (see Appendix A.2.1).  The default mask generation function is
        MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
        generation functions based on a hash function), it is RECOMMENDED
        that the underlying hash function be the same as the one
        identified by hashAlgorithm; see Note 2 in Section 9.1 for further
        comments.

     o  saltLength is the octet length of the salt.  It SHALL be an
        integer.  For a given hashAlgorithm, the default value of
        saltLength is the octet length of the hash value.  Unlike the
        other fields of type RSASSA-PSS-params, saltLength does not need
        to be fixed for a given RSA key pair.

     o  trailerField is the trailer field number, for compatibility with
        IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
        document, which represents the trailer field with hexadecimal
        value 0xbc.  Other trailer fields (including the trailer field
        HashID || 0xcc in IEEE 1363a) are not supported in this document.

         TrailerField ::= INTEGER { trailerFieldBC(1) }

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

         rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
             algorithm   id-RSASSA-PSS,
             parameters  RSASSA-PSS-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 saltLength          20,
                 trailerField        trailerFieldBC
             }
         }

         RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
             {PKCS1Algorithms}
         }

     Note: In some applications, the hash function underlying a signature
     scheme is identified separately from the rest of the operations in
     the signature scheme.  For instance, in PKCS #7 [RFC2315], a hash
     function identifier is placed before the message and a "digest
     encryption" algorithm identifier (indicating the rest of the
     operations) is carried with the signature.  In order for PKCS #7 to
     support the RSASSA-PSS signature scheme, an object identifier would
     need to be defined for the operations in RSASSA-PSS after the hash
     function (analogous to the RSAEncryption OID for the
     RSASSA-PKCS1-v1_5 scheme).  S/MIME Cryptographic Message Syntax (CMS)
     [RFC5652] takes a different approach.  Although a hash function
     identifier is placed before the message, an algorithm identifier for
     the full signature scheme may be carried with a CMS signature (this
     is done for DSA signatures).  Following this convention, the
     id-RSASSA-PSS OID can be used to identify RSASSA-PSS signatures in
     CMS.  Since CMS is considered the successor to PKCS #7 and new
     developments such as the addition of support for RSASSA-PSS will be
     pursued with respect to CMS rather than PKCS #7, an OID for the "rest
     of" RSASSA-PSS is not defined in this version of PKCS #1.
-/
/-- The listed hash function an AlgorithmIdentifier names, if any. -/
def digestOf (a : AlgId) : Option Digest := allDigests.find? (fun d => decide (a.algorithm = d.oid))

/- RFC text (verbatim):
RFC 8017 B.1:
  B.1.  Hash Functions

     Hash functions are used in the operations contained in Sections 7 and
     9.  Hash functions are deterministic, meaning that the output is
     completely determined by the input.  Hash functions take octet
     strings of variable length and generate fixed-length octet strings.
     The hash functions used in the operations contained in Sections 7 and
     9 should generally be collision-resistant.  This means that it is
     infeasible to find two distinct inputs to the hash function that
     produce the same output.  A collision-resistant hash function also
     has the desirable property of being one-way; this means that given an
     output, it is infeasible to find an input whose hash is the specified
     output.  In addition to the requirements, the hash function should
     yield a mask generation function (Appendix B.2) with pseudorandom
     output.

     Nine hash functions are given as examples for the encoding methods in
     this document: MD2 [RFC1319] (which was retired by [RFC6149]), MD5
     [RFC1321], SHA-1, SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224,
     and SHA-512/256 [SHS].  For the RSAES-OAEP encryption scheme and
     EMSA-PSS encoding method, only SHA-1, SHA-224, SHA-256, SHA-384, SHA-
     512, SHA-512/224, and SHA-512/256 are RECOMMENDED.  For the EMSA-
     PKCS1-v1_5 encoding method, SHA-224, SHA-256, SHA-384, SHA-512, SHA-
     512/224, and SHA-512/256 are RECOMMENDED for new applications.  MD2,
     MD5, and SHA-1 are recommended only for compatibility with existing
     applications based on PKCS #1 v1.5.

     The object identifiers id-md2, id-md5, id-sha1, id-sha224, id-sha256,
     id-sha384, id-sha512, id-sha512/224, and id-sha512/256 identify the
     respective hash functions:

         id-md2      OBJECT IDENTIFIER ::= {
             iso (1) member-body (2) us (840) rsadsi (113549)
             digestAlgorithm (2) 2
         }

         id-md5      OBJECT IDENTIFIER ::= {
             iso (1) member-body (2) us (840) rsadsi (113549)
             digestAlgorithm (2) 5
         }

         id-sha1    OBJECT IDENTIFIER ::= {
             iso(1) identified-organization(3) oiw(14) secsig(3)
              algorithms(2) 26
         }

         id-sha224    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 4
         }

         id-sha256    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 1
         }

         id-sha384    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 2
         }

         id-sha512    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 3
         }

         id-sha512-224    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 5
         }

         id-sha512-256    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 6
         }

     The parameters field associated with these OIDs in a value of type
     AlgorithmIdentifier SHALL have a value of type NULL.

     The parameters field associated with id-md2 and id-md5 in a value of
     type AlgorithmIdentifier shall have a value of type NULL.

     The parameters field associated with id-sha1, id-sha224, id-sha256,
     id-sha384, id-sha512, id-sha512/224, and id-sha512/256 should
     generally be omitted, but if present, it shall have a value of type
     NULL.

     This is to align with the definitions originally promulgated by NIST.
     For the SHA algorithms, implementations MUST accept
     AlgorithmIdentifier values both without parameters and with NULL
     parameters.

     Exception: When formatting the DigestInfoValue in EMSA-PKCS1-v1_5
     (see Section 9.2), the parameters field associated with id-sha1,
     id-sha224, id-sha256, id-sha384, id-sha512, id-sha512/224, and
     id-sha512/256 shall have a value of type NULL.  This is to maintain
     compatibility with existing implementations and with the numeric
     information values already published for EMSA-PKCS1-v1_5, which are
     also reflected in IEEE 1363a [IEEE1363A].

     Note: Version 1.5 of PKCS #1 also allowed for the use of MD4 in
     signature schemes.  The cryptanalysis of MD4 has progressed
     significantly in the intervening years.  For example, Dobbertin [MD4]
     demonstrated how to find collisions for MD4 and that the first two
     rounds of MD4 are not one-way [MD4FIRST].  Because of these results
     and others (e.g., [MD4LAST]), MD4 is NOT RECOMMENDED.

     Further advances have been made in the cryptanalysis of MD2 and MD5,
     especially after the findings of Stevens et al.  [PREFIX] on chosen-

     prefix collisions on MD5.  MD2 and MD5 should be considered
     cryptographically broken and removed from existing applications.
     This version of the standard supports MD2 and MD5 just for backwards-
     compatibility reasons.

     There have also been advances in the cryptanalysis of SHA-1.
     Particularly, the results of Wang et al.  [SHA1CRYPT] (which have
     been independently verified by M.  Cochran in his analysis [COCHRAN])
     on using a differential path to find collisions in SHA-1, which
     conclude that the security strength of the SHA-1 hashing algorithm is
     significantly reduced.  However, this reduction is not significant
     enough to warrant the removal of SHA-1 from existing applications,
     but its usage is only recommended for backwards-compatibility
     reasons.

     To address these concerns, only SHA-224, SHA-256, SHA-384, SHA-512,
     SHA-512/224, and SHA-512/256 are RECOMMENDED for new applications.
     As of today, the best (known) collision attacks against these hash
     functions are generic attacks with complexity 2L/2, where L is the
     bit length of the hash output.  For the signature schemes in this
     document, a collision attack is easily translated into a signature
     forgery.  Therefore, the value L / 2 should be at least equal to the
     desired security level in bits of the signature scheme (a security
     level of B bits means that the best attack has complexity 2B).  The
     same rule of thumb can be applied to RSAES-OAEP; it is RECOMMENDED
     that the bit length of the seed (which is equal to the bit length of
     the hash output) be twice the desired security level in bits.
-/
/-- RFC 8017 B.1: the parameters of id-sha1 ... id-sha512/256 "should
generally be omitted, but if present, it shall have a value of type NULL",
and "implementations MUST accept AlgorithmIdentifier values both without
parameters and with NULL parameters". -/
def HashParamsOk (a : AlgId) : Prop := a.parameters = none ∨ a.parameters = some nullTlv

/- RFC text (verbatim):
RFC 8017 A.2.1:
  A.2.1.  RSAES-OAEP

     The object identifier id-RSAES-OAEP identifies the RSAES-OAEP
     encryption scheme.

         id-RSAES-OAEP    OBJECT IDENTIFIER ::= { pkcs-1 7 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSAES-OAEP-params:

     RSAES-OAEP-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm     DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm  DEFAULT mgf1SHA1,
         pSourceAlgorithm   [2] PSourceAlgorithm  DEFAULT pSpecifiedEmpty
     }

     The fields of type RSAES-OAEP-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms.  For
        a discussion of supported hash functions, see Appendix B.1.

         HashAlgorithm ::= AlgorithmIdentifier {
            {OAEP-PSSDigestAlgorithms}
         }

         OAEP-PSSDigestAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-sha1       PARAMETERS NULL }|
             { OID id-sha224     PARAMETERS NULL }|
             { OID id-sha256     PARAMETERS NULL }|
             { OID id-sha384     PARAMETERS NULL }|
             { OID id-sha512     PARAMETERS NULL }|
             { OID id-sha512-224 PARAMETERS NULL }|
             { OID id-sha512-256 PARAMETERS NULL },
             ...  -- Allows for future expansion --
         }

     The default hash function is SHA-1:

         sha1    HashAlgorithm ::= {
             algorithm   id-sha1,
             parameters  SHA1Parameters : NULL
         }

         SHA1Parameters ::= NULL

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set
        PKCS1MGFAlgorithms, which for this version SHALL consist of
        id-mgf1, identifying the MGF1 mask generation function (see
        Appendix B.2.1).  The parameters field associated with id-mgf1
        SHALL be an algorithm ID with an OID in the set
        OAEP-PSSDigestAlgorithms, identifying the hash function on which
        MGF1 is based.

         MaskGenAlgorithm ::= AlgorithmIdentifier { {PKCS1MGFAlgorithms} }

         PKCS1MGFAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-mgf1 PARAMETERS HashAlgorithm },
             ...  -- Allows for future expansion --
         }

     o  The default mask generation function is MGF1 with SHA-1:

         mgf1SHA1    MaskGenAlgorithm ::= {
             algorithm   id-mgf1,
             parameters  HashAlgorithm : sha1
         }

     o  pSourceAlgorithm identifies the source (and possibly the value) of
        the label L.  It SHALL be an algorithm ID with an OID in the set
        PKCS1PSourceAlgorithms, which for this version SHALL consist of
        id-pSpecified, indicating that the label is specified explicitly.
        The parameters field associated with id-pSpecified SHALL have a
        value of type OCTET STRING, containing the label.  In previous
        versions of this specification, the term "encoding parameters" was
        used rather than "label", hence the name of the type below.

         PSourceAlgorithm ::= AlgorithmIdentifier {
            {PKCS1PSourceAlgorithms}
         }

         PKCS1PSourceAlgorithms    ALGORITHM-IDENTIFIER ::= {
             { OID id-pSpecified PARAMETERS EncodingParameters },
             ...  -- Allows for future expansion --
         }

         id-pSpecified    OBJECT IDENTIFIER ::= { pkcs-1 9 }

         EncodingParameters ::= OCTET STRING(SIZE(0..MAX))

     o  The default label is an empty string (so that lHash will contain
        the hash of the empty string):

         pSpecifiedEmpty    PSourceAlgorithm ::= {
             algorithm   id-pSpecified,
             parameters  EncodingParameters : emptyString
         }

         emptyString    EncodingParameters ::= ''H

     If all of the default values of the fields in RSAES-OAEP-params are
     used, then the algorithm identifier will have the following value:

         rSAES-OAEP-Default-Identifier    RSAES-AlgorithmIdentifier ::= {
             algorithm   id-RSAES-OAEP,
             parameters  RSAES-OAEP-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 pSourceAlgorithm    pSpecifiedEmpty
             }
         }

         RSAES-AlgorithmIdentifier ::= AlgorithmIdentifier  {
             {PKCS1Algorithms}
         }
-/
/-- The hash function inside id-mgf1 parameters: RFC 8017 A.2.1, "The
parameters field associated with id-mgf1 SHALL be an algorithm ID with an OID
in the set OAEP-PSSDigestAlgorithms". RFC 8017 Appendix C, an ASN.1
comment: "When id-mgf1 is used in an AlgorithmIdentifier, the parameters
-- MUST be present and MUST be a HashAlgorithm". -/
def Mgf1HashOf (m : AlgId) (h : AlgId) : Prop := ∃ p, m.parameters = some p ∧ AlgIdTlv p h

/- RFC text (verbatim):
RFC 8017 A.2.3:
  A.2.3.  RSASSA-PSS

     The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
     encryption scheme.

         id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

     RSASSA-PSS-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
         saltLength         [2] INTEGER            DEFAULT 20,
         trailerField       [3] TrailerField       DEFAULT trailerFieldBC
     }

     The fields of type RSASSA-PSS-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
        Appendix A.2.1).  The default hash function is SHA-1.

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
        (see Appendix A.2.1).  The default mask generation function is
        MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
        generation functions based on a hash function), it is RECOMMENDED
        that the underlying hash function be the same as the one
        identified by hashAlgorithm; see Note 2 in Section 9.1 for further
        comments.

     o  saltLength is the octet length of the salt.  It SHALL be an
        integer.  For a given hashAlgorithm, the default value of
        saltLength is the octet length of the hash value.  Unlike the
        other fields of type RSASSA-PSS-params, saltLength does not need
        to be fixed for a given RSA key pair.

     o  trailerField is the trailer field number, for compatibility with
        IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
        document, which represents the trailer field with hexadecimal
        value 0xbc.  Other trailer fields (including the trailer field
        HashID || 0xcc in IEEE 1363a) are not supported in this document.

         TrailerField ::= INTEGER { trailerFieldBC(1) }

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

         rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
             algorithm   id-RSASSA-PSS,
             parameters  RSASSA-PSS-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 saltLength          20,
                 trailerField        trailerFieldBC
             }
         }

         RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
             {PKCS1Algorithms}
         }

     Note: In some applications, the hash function underlying a signature
     scheme is identified separately from the rest of the operations in
     the signature scheme.  For instance, in PKCS #7 [RFC2315], a hash
     function identifier is placed before the message and a "digest
     encryption" algorithm identifier (indicating the rest of the
     operations) is carried with the signature.  In order for PKCS #7 to
     support the RSASSA-PSS signature scheme, an object identifier would
     need to be defined for the operations in RSASSA-PSS after the hash
     function (analogous to the RSAEncryption OID for the
     RSASSA-PKCS1-v1_5 scheme).  S/MIME Cryptographic Message Syntax (CMS)
     [RFC5652] takes a different approach.  Although a hash function
     identifier is placed before the message, an algorithm identifier for
     the full signature scheme may be carried with a CMS signature (this
     is done for DSA signatures).  Following this convention, the
     id-RSASSA-PSS OID can be used to identify RSASSA-PSS signatures in
     CMS.  Since CMS is considered the successor to PKCS #7 and new
     developments such as the addition of support for RSASSA-PSS will be
     pursued with respect to CMS rather than PKCS #7, an OID for the "rest
     of" RSASSA-PSS is not defined in this version of PKCS #1.

RFC 4055 3.1:
  3.1.  RSASSA-PSS Public Keys

     When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
     MUST employ the RSASSA-PSS-params syntax.  The parameters may be
     either absent or present when used as subject public key information.
     The parameters MUST be present when used in the algorithm identifier
     associated with a signature value.

     When signing, it is RECOMMENDED that the parameters, except for
     possibly saltLength, remain fixed for all usages of a given RSA key
     pair.

        id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }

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
           the default hash function is SHA-1.  Implementations MUST
           support SHA-1 and MAY support any of the other one-way hash
           functions listed in Section 2.1.  Implementations that perform
           signature generation MUST omit the hashAlgorithm field when
           SHA-1 is used, indicating that the default algorithm was used.
           Implementations that perform signature validation MUST
           recognize both the sha1Identifier algorithm identifier and an
           absent hashAlgorithm field as an indication that SHA-1 was
           used.

        maskGenAlgorithm

           The maskGenAlgorithm field identifies the mask generation
           function.  The default mask generation function is MGF1 with
           SHA-1.  For MGF1, it is strongly RECOMMENDED that the
           underlying hash function be the same as the one identified by
           hashAlgorithm.  Implementations MUST support MGF1.  MGF1
           requires a one-way hash function that is identified in the
           parameters field of the MGF1 algorithm identifier.
           Implementations MUST support SHA-1 and MAY support any of the

           other one-way hash functions listed in section Section 2.1.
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

        saltLength

           The saltLength field is the octet length of the salt.  For a
           given hashAlgorithm, the recommended value of saltLength is the
           number of octets in the hash value.  Unlike the other fields of
           type RSASSA-PSS-params, saltLength does not need to be fixed
           for a given RSA key pair; a different value could be used for
           each RSASSA-PSS signature generated.

        trailerField

           The trailerField field is an integer.  It provides
           compatibility with IEEE Std 1363a-2004 [P1363A].  The value
           MUST be 1, which represents the trailer field with hexadecimal
           value 0xBC.  Other trailer fields, including the trailer field
           composed of HashID concatenated with 0xCC that is specified in
           IEEE Std 1363a, are not supported.  Implementations that
           perform signature generation MUST omit the trailerField field,
           indicating that the default trailer field value was used.
           Implementations that perform signature validation MUST
           recognize both a present trailerField field with value 1 and an
           absent trailerField field.

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

        rSASSA-PSS-Default-Identifier  AlgorithmIdentifier  ::=  {
                             id-RSASSA-PSS, rSASSA-PSS-Default-Params }

        rSASSA-PSS-Default-Params RSASSA-PSS-Params ::= {
                             sha1Identifier, mgf1SHA1Identifier, 20, 1}
-/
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

/- RFC text (verbatim):
RFC 8017 A.2.3:
  A.2.3.  RSASSA-PSS

     The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
     encryption scheme.

         id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

     RSASSA-PSS-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
         saltLength         [2] INTEGER            DEFAULT 20,
         trailerField       [3] TrailerField       DEFAULT trailerFieldBC
     }

     The fields of type RSASSA-PSS-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
        Appendix A.2.1).  The default hash function is SHA-1.

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
        (see Appendix A.2.1).  The default mask generation function is
        MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
        generation functions based on a hash function), it is RECOMMENDED
        that the underlying hash function be the same as the one
        identified by hashAlgorithm; see Note 2 in Section 9.1 for further
        comments.

     o  saltLength is the octet length of the salt.  It SHALL be an
        integer.  For a given hashAlgorithm, the default value of
        saltLength is the octet length of the hash value.  Unlike the
        other fields of type RSASSA-PSS-params, saltLength does not need
        to be fixed for a given RSA key pair.

     o  trailerField is the trailer field number, for compatibility with
        IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
        document, which represents the trailer field with hexadecimal
        value 0xbc.  Other trailer fields (including the trailer field
        HashID || 0xcc in IEEE 1363a) are not supported in this document.

         TrailerField ::= INTEGER { trailerFieldBC(1) }

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

         rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
             algorithm   id-RSASSA-PSS,
             parameters  RSASSA-PSS-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 saltLength          20,
                 trailerField        trailerFieldBC
             }
         }

         RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
             {PKCS1Algorithms}
         }

     Note: In some applications, the hash function underlying a signature
     scheme is identified separately from the rest of the operations in
     the signature scheme.  For instance, in PKCS #7 [RFC2315], a hash
     function identifier is placed before the message and a "digest
     encryption" algorithm identifier (indicating the rest of the
     operations) is carried with the signature.  In order for PKCS #7 to
     support the RSASSA-PSS signature scheme, an object identifier would
     need to be defined for the operations in RSASSA-PSS after the hash
     function (analogous to the RSAEncryption OID for the
     RSASSA-PKCS1-v1_5 scheme).  S/MIME Cryptographic Message Syntax (CMS)
     [RFC5652] takes a different approach.  Although a hash function
     identifier is placed before the message, an algorithm identifier for
     the full signature scheme may be carried with a CMS signature (this
     is done for DSA signatures).  Following this convention, the
     id-RSASSA-PSS OID can be used to identify RSASSA-PSS signatures in
     CMS.  Since CMS is considered the successor to PKCS #7 and new
     developments such as the addition of support for RSASSA-PSS will be
     pursued with respect to CMS rather than PKCS #7, an OID for the "rest
     of" RSASSA-PSS is not defined in this version of PKCS #1.

RFC 4055 3.1:
  3.1.  RSASSA-PSS Public Keys

     When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
     MUST employ the RSASSA-PSS-params syntax.  The parameters may be
     either absent or present when used as subject public key information.
     The parameters MUST be present when used in the algorithm identifier
     associated with a signature value.

     When signing, it is RECOMMENDED that the parameters, except for
     possibly saltLength, remain fixed for all usages of a given RSA key
     pair.

        id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }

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
           the default hash function is SHA-1.  Implementations MUST
           support SHA-1 and MAY support any of the other one-way hash
           functions listed in Section 2.1.  Implementations that perform
           signature generation MUST omit the hashAlgorithm field when
           SHA-1 is used, indicating that the default algorithm was used.
           Implementations that perform signature validation MUST
           recognize both the sha1Identifier algorithm identifier and an
           absent hashAlgorithm field as an indication that SHA-1 was
           used.

        maskGenAlgorithm

           The maskGenAlgorithm field identifies the mask generation
           function.  The default mask generation function is MGF1 with
           SHA-1.  For MGF1, it is strongly RECOMMENDED that the
           underlying hash function be the same as the one identified by
           hashAlgorithm.  Implementations MUST support MGF1.  MGF1
           requires a one-way hash function that is identified in the
           parameters field of the MGF1 algorithm identifier.
           Implementations MUST support SHA-1 and MAY support any of the

           other one-way hash functions listed in section Section 2.1.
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

        saltLength

           The saltLength field is the octet length of the salt.  For a
           given hashAlgorithm, the recommended value of saltLength is the
           number of octets in the hash value.  Unlike the other fields of
           type RSASSA-PSS-params, saltLength does not need to be fixed
           for a given RSA key pair; a different value could be used for
           each RSASSA-PSS signature generated.

        trailerField

           The trailerField field is an integer.  It provides
           compatibility with IEEE Std 1363a-2004 [P1363A].  The value
           MUST be 1, which represents the trailer field with hexadecimal
           value 0xBC.  Other trailer fields, including the trailer field
           composed of HashID concatenated with 0xCC that is specified in
           IEEE Std 1363a, are not supported.  Implementations that
           perform signature generation MUST omit the trailerField field,
           indicating that the default trailer field value was used.
           Implementations that perform signature validation MUST
           recognize both a present trailerField field with value 1 and an
           absent trailerField field.

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

        rSASSA-PSS-Default-Identifier  AlgorithmIdentifier  ::=  {
                             id-RSASSA-PSS, rSASSA-PSS-Default-Params }

        rSASSA-PSS-Default-Params RSASSA-PSS-Params ::= {
                             sha1Identifier, mgf1SHA1Identifier, 20, 1}
-/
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

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 5480 2.1.1:
  2.1.1.  Unrestricted Algorithm Identifier and Parameters

     The "unrestricted" algorithm identifier is:

       id-ecPublicKey OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

     The public key (ECPoint) syntax is described in Section 2.2.

     The parameter for id-ecPublicKey is as follows and MUST always be
     present:

       ECParameters ::= CHOICE {
         namedCurve         OBJECT IDENTIFIER
         -- implicitCurve   NULL
         -- specifiedCurve  SpecifiedECDomain
       }
         -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
         -- Details for SpecifiedECDomain can be found in [X9.62].
         -- Any future additions to this CHOICE should be coordinated
         -- with ANSI X9.

     The fields in ECParameters have the following meanings:

        o namedCurve identifies all the required values for a particular
          set of elliptic curve domain parameters to be represented by an
          object identifier.  This choice MUST be supported.  See Section
          2.1.1.1.

        o implicitCurve allows the elliptic curve domain parameters to be
          inherited.  This choice MUST NOT be used.

        o specifiedCurve, which is of type SpecifiedECDomain type (defined
          in [X9.62]), allows all of the elliptic curve domain parameters
          to be explicitly specified.  This choice MUST NOT be used.  See
          Section 5, "ASN.1 Considerations".

     The addition of any new choices in ECParameters needs to be
     coordinated with ANSI X9.

     The AlgorithmIdentifier within SubjectPublicKeyInfo is the only place
     within a certificate where the elliptic curve domain parameters may
     be located.  If the elliptic curve domain parameters are not present,
     then clients MUST reject the certificate.

RFC 8410 3:
  3.  Curve25519 and Curve448 Algorithm Identifiers

     Certificates conforming to [RFC5280] can convey a public key for any
     public key algorithm.  The certificate indicates the algorithm
     through an algorithm identifier.  An algorithm identifier consists of
     an OID and optional parameters.

     The AlgorithmIdentifier type, which is included for convenience, is
     defined as follows:

     AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm   OBJECT IDENTIFIER,
         parameters  ANY DEFINED BY algorithm OPTIONAL
     }

     The fields in AlgorithmIdentifier have the following meanings:

     o  algorithm identifies the cryptographic algorithm with an object
        identifier.  Four such OIDs are defined below.

     o  parameters, which are optional, are the associated parameters for
        the algorithm identifier in the algorithm field.

     In this document, we define four new OIDs for identifying the
     different curve/algorithm pairs: the curves being curve25519 and
     curve448 and the algorithms being ECDH and EdDSA in pure mode.  For
     all of the OIDs, the parameters MUST be absent.

     It is possible to find systems that require the parameters to be
     present.  This can be due to either a defect in the original 1997
     syntax or a programming error where developers never got input where
     this was not true.  The optimal solution is to fix these systems;
     where this is not possible, the problem needs to be restricted to
     that subsystem and not propagated to the Internet.

     The same algorithm identifiers are used for identifying a public key,
     a private key, and a signature (for the two EdDSA related OIDs).
     Additional encoding information is provided below for each of these
     locations.

     id-X25519    OBJECT IDENTIFIER ::= { 1 3 101 110 }
     id-X448      OBJECT IDENTIFIER ::= { 1 3 101 111 }
     id-Ed25519   OBJECT IDENTIFIER ::= { 1 3 101 112 }
     id-Ed448     OBJECT IDENTIFIER ::= { 1 3 101 113 }
-/
/-- MUST rules on privateKeyAlgorithm, whose parameters are read under the
outer rules `r`. -/
def AlgMust (r : Rules) (a : AlgId) : Error → Prop
  | .algorithmParameters =>
      match classify a.algorithm with
      -- RFC 8017 A.1: the parameters "SHALL have a value of type NULL";
      -- RFC 8017 Appendix C (comment on rsaEncryption): "the parameters MUST be
      -- present and MUST be NULL".
      | .rsa => ¬ ∃ p, a.parameters = some p ∧ NullNode p
      -- RFC 8017 Appendix C requires present RSASSA-PSS-params.
      -- RFC 4055 Section 3.1's absence exception is for SubjectPublicKeyInfo.
      | .rsaPss =>
          a.parameters = none ∨
          (∃ p, a.parameters = some p ∧ ¬ ∃ pp, PssParamsTlv r p pp) ∨
          (∃ p pp, a.parameters = some p ∧ PssParamsTlv r p pp ∧ PssMust pp .algorithmParameters)
      -- RFC 5480 2.1.1 and 2.1.2: ECParameters "MUST always be present";
      -- only namedCurve; implicitCurve and specifiedCurve "MUST NOT be used".
      | .ec _ => a.parameters = none ∨ ∃ p, a.parameters = some p ∧ ¬ ∃ o, OidNode p o
      -- RFC 8410 Section 3: "For all of the OIDs, the parameters MUST be absent."
      | .curve _ => a.parameters ≠ none
      | .unknown => False
  | _ => False

/- RFC text (verbatim):
RFC 5480 2.1.1:
  2.1.1.  Unrestricted Algorithm Identifier and Parameters

     The "unrestricted" algorithm identifier is:

       id-ecPublicKey OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

     The public key (ECPoint) syntax is described in Section 2.2.

     The parameter for id-ecPublicKey is as follows and MUST always be
     present:

       ECParameters ::= CHOICE {
         namedCurve         OBJECT IDENTIFIER
         -- implicitCurve   NULL
         -- specifiedCurve  SpecifiedECDomain
       }
         -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
         -- Details for SpecifiedECDomain can be found in [X9.62].
         -- Any future additions to this CHOICE should be coordinated
         -- with ANSI X9.

     The fields in ECParameters have the following meanings:

        o namedCurve identifies all the required values for a particular
          set of elliptic curve domain parameters to be represented by an
          object identifier.  This choice MUST be supported.  See Section
          2.1.1.1.

        o implicitCurve allows the elliptic curve domain parameters to be
          inherited.  This choice MUST NOT be used.

        o specifiedCurve, which is of type SpecifiedECDomain type (defined
          in [X9.62]), allows all of the elliptic curve domain parameters
          to be explicitly specified.  This choice MUST NOT be used.  See
          Section 5, "ASN.1 Considerations".

     The addition of any new choices in ECParameters needs to be
     coordinated with ANSI X9.

     The AlgorithmIdentifier within SubjectPublicKeyInfo is the only place
     within a certificate where the elliptic curve domain parameters may
     be located.  If the elliptic curve domain parameters are not present,
     then clients MUST reject the certificate.
-/
/-- RFC 5958 Appendix A: PrivateKeyAlgorithms is an open set ("For local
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

/- RFC text (verbatim):
RFC 5480 2.2:
  2.2.  Subject Public Key

     The subjectPublicKey from SubjectPublicKeyInfo is the ECC public key.
     ECC public keys have the following syntax:

       ECPoint ::= OCTET STRING

     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.  The hybrid form of the ECC
     public key from [X9.62] MUST NOT be used.  As specified in [SEC1]:

        o The elliptic curve public key (a value of type ECPoint that is
          an OCTET STRING) is mapped to a subjectPublicKey (a value of
          type BIT STRING) as follows: the most significant bit of the
          OCTET STRING value becomes the most significant bit of the BIT
          STRING value, and so on; the least significant bit of the OCTET
          STRING becomes the least significant bit of the BIT STRING.
          Conversion routines are found in Sections 2.3.1 and 2.3.2 of
          [SEC1].

        o The first octet of the OCTET STRING indicates whether the key is
          compressed or uncompressed.  The uncompressed form is indicated
          by 0x04 and the compressed form is indicated by either 0x02 or
          0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
          any other value is included in the first octet.
-/
/-- Whole octets with first octet 0x04 (uncompressed), 0x02 or 0x03
(compressed); "The public key MUST be rejected if any other value is included
in the first octet"; the hybrid form "MUST NOT be used". -/
def EcPointPrefixOk (bits : List Bool) : Prop :=
  bits.length % 8 = 0 ∧ ∃ x rest, bitsToBytes bits = x :: rest ∧ (x = 2 ∨ x = 3 ∨ x = 4)

/- RFC text (verbatim):
SEC 1 2.3.3:
  2.3.3     Elliptic-Curve-Point-to-Octet-String Conversion

  Elliptic curve points should be converted to octet strings as described in this section. Informally,
  if point compression is being used, the idea is that the compressed y-coordinate is placed in the
  leftmost octet of the octet string along with an indication that point compression is on, and the
  x-coordinate is placed in the remainder of the octet string; otherwise if point compression is off,
  the leftmost octet indicates that point compression is off, and the remainder of the octet string
  contains the x-coordinate followed by the y-coordinate. Formally the conversion routine is specified
  as follows:
  Setup: Decide whether or not to represent points using point compression.
  Input: A point P on an elliptic curve over Fq defined by the field elements a, b.
  Output: An octet string M of length mlen octets where mlen = 1 if P = O, mlen = d(log2 q)/8e+1
  if P 6= O and point compression is used, and mlen = 2d(log2 q)/8e + 1 if P 6= O and point
  compression is not used.
  Actions: Convert P to an octet string M = M0 M1 . . . Mmlen−1 as follows:

    1. If P = O, output M = 0016 .

    2. If P = (xP , yP ) 6= O and point compression is being used, proceed as follows:

          2.1. Convert the field element xP to an octet string X of length d(log2 q)/8e octets using the
               conversion routine specified in Section 2.3.5.
          2.2. Derive from yP a single bit ỹP as follows (this allows the y-coordinate to be represented
               compactly using a single bit):
            2.2.1. If q = p is an odd prime, set ỹP = yP (mod 2).
            2.2.2. If q = 2m , set ỹP = 0 if xP = 0, otherwise compute z = zm−1 xm−1 + · · · + z1 x + z0
                   such that z = yP x−1P and set ỹP = z0 .

  Page 10 of 138                                                           §2 Mathematical Foundations
  SEC 1 Ver. 2.0                                                      2.3 Data Types and Conversions

          2.3. Assign the value 0216 to the single octet Y if ỹP = 0, or the value 0316 if ỹP = 1.
          2.4. Output M = Y k X.

    3. If P = (xP , yP ) 6= O and point compression is not being used, proceed as follows:

          3.1. Convert the field element xP to an octet string X of length d(log2 q)/8e octets using the
               conversion routine specified in Section 2.3.5.
          3.2. Convert the field element yP to an octet string Y of length d(log2 q)/8e octets using the
               conversion routine specified in Section 2.3.5.
          3.3. Output M = 0416 k X k Y .
-/
/-- SEC 1 2.3.3: an uncompressed point is 0x04 and two field elements, a
compressed point 0x02 or 0x03 and one. -/
def EcPointLengthOk (c : Curve) (bits : List Bool) : Prop :=
  ∃ x rest, bitsToBytes bits = x :: rest ∧
    ((x = 4 ∧ rest.length = 2 * c.fieldBytes) ∨ ((x = 2 ∨ x = 3) ∧ rest.length = c.fieldBytes))

/- RFC text (verbatim):
RFC 5480 2.2:
  2.2.  Subject Public Key

     The subjectPublicKey from SubjectPublicKeyInfo is the ECC public key.
     ECC public keys have the following syntax:

       ECPoint ::= OCTET STRING

     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.  The hybrid form of the ECC
     public key from [X9.62] MUST NOT be used.  As specified in [SEC1]:

        o The elliptic curve public key (a value of type ECPoint that is
          an OCTET STRING) is mapped to a subjectPublicKey (a value of
          type BIT STRING) as follows: the most significant bit of the
          OCTET STRING value becomes the most significant bit of the BIT
          STRING value, and so on; the least significant bit of the OCTET
          STRING becomes the least significant bit of the BIT STRING.
          Conversion routines are found in Sections 2.3.1 and 2.3.2 of
          [SEC1].

        o The first octet of the OCTET STRING indicates whether the key is
          compressed or uncompressed.  The uncompressed form is indicated
          by 0x04 and the compressed form is indicated by either 0x02 or
          0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
          any other value is included in the first octet.
-/
def EcPointCompressed (bits : List Bool) : Prop :=
  ∃ x rest, bitsToBytes bits = x :: rest ∧ (x = 2 ∨ x = 3)

/- RFC text (verbatim):
RFC 5480 2.2:
  2.2.  Subject Public Key

     The subjectPublicKey from SubjectPublicKeyInfo is the ECC public key.
     ECC public keys have the following syntax:

       ECPoint ::= OCTET STRING

     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.  The hybrid form of the ECC
     public key from [X9.62] MUST NOT be used.  As specified in [SEC1]:

        o The elliptic curve public key (a value of type ECPoint that is
          an OCTET STRING) is mapped to a subjectPublicKey (a value of
          type BIT STRING) as follows: the most significant bit of the
          OCTET STRING value becomes the most significant bit of the BIT
          STRING value, and so on; the least significant bit of the OCTET
          STRING becomes the least significant bit of the BIT STRING.
          Conversion routines are found in Sections 2.3.1 and 2.3.2 of
          [SEC1].

        o The first octet of the OCTET STRING indicates whether the key is
          compressed or uncompressed.  The uncompressed form is indicated
          by 0x04 and the compressed form is indicated by either 0x02 or
          0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
          any other value is included in the first octet.
-/
def EcPublicMust (curve : Option Curve) (bits : List Bool) : Error → Prop
  | .publicKeyFormat => ¬ EcPointPrefixOk bits ∨ ∃ c, curve = some c ∧ ¬ EcPointLengthOk c bits
  | _ => False

/- RFC text (verbatim):
RFC 5480 2.2:
  2.2.  Subject Public Key

     The subjectPublicKey from SubjectPublicKeyInfo is the ECC public key.
     ECC public keys have the following syntax:

       ECPoint ::= OCTET STRING

     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.  The hybrid form of the ECC
     public key from [X9.62] MUST NOT be used.  As specified in [SEC1]:

        o The elliptic curve public key (a value of type ECPoint that is
          an OCTET STRING) is mapped to a subjectPublicKey (a value of
          type BIT STRING) as follows: the most significant bit of the
          OCTET STRING value becomes the most significant bit of the BIT
          STRING value, and so on; the least significant bit of the OCTET
          STRING becomes the least significant bit of the BIT STRING.
          Conversion routines are found in Sections 2.3.1 and 2.3.2 of
          [SEC1].

        o The first octet of the OCTET STRING indicates whether the key is
          compressed or uncompressed.  The uncompressed form is indicated
          by 0x04 and the compressed form is indicated by either 0x02 or
          0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
          any other value is included in the first octet.

SEC 1 3.2.2.1:
  3.2.2.1   Elliptic Curve Public Key Validation Primitive
  The elliptic curve public key validation primitive should be used to check that an elliptic curve
  public key is valid as follows:
  Input: Valid elliptic curve domain parameters T = (p, a, b, G, n, h) or (m, f (x), a, b, G, n, h), and
  an elliptic curve public key Q = (xQ , yQ ) associated with T .
  Output: An indication of whether the elliptic curve public key is valid or not — either “valid” or
  “invalid”.
  Actions: Validate the elliptic curve public key as follows:

    1. Check that Q 6= O.

    2. If T represents elliptic curve domain parameters over Fp , check that xQ and yQ are integers
       in the interval [0, p − 1], and that:
                                         2
                                        yQ ≡ x3Q + axQ + b    (mod p).

    3. If T represents elliptic curve domain parameters over F2m , check that xQ and yQ are binary
       polynomials of degree at most m − 1, and that:
                                      2
                                     yQ + xQ yQ = x3Q + ax2Q + b in F2m .

    4. Check that nQ = O.

    5. If any of the checks fail, output “invalid”, otherwise output “valid”.

  Page 24 of 138                                                      §3 Cryptographic Components
  SEC 1 Ver. 2.0                                                           3.2 Elliptic Curve Key Pairs

  In the routine above, Steps 1, 2, and 3 check that Q is a point on E other than the point at infinity,
  and Step 4 checks that Q is a scalar multiple of G.
  In Step 4, it may not be necessary to compute the point nQ. For example, if h = 1, then nQ = O
  is implied by the checks in Steps 2 and 3, because this property holds for all points Q ∈ E. If
  h = 2 and T represents elliptic curve domain parameters over F2m , then it suffices to check that
  the trace of xQ is 1. Similar checks may be performed in other situations where h is small.
-/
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

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
/-- Where an ECPrivateKey is read: on its own, or inside PrivateKeyInfo with
the privateKeyAlgorithm parameters (the ECParameters there, if any). -/
inductive EcCtx
  | standalone
  | inPkcs8 (outer : Option Node)

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
/-- The ECParameters that name the key's curve: its own, else the
privateKeyAlgorithm's. -/
def ecKeyParams (ctx : EcCtx) (k : EcPrivateKey) : Option Node :=
  match k.parameters, ctx with
  | some p, _ => some p
  | none, .inPkcs8 o => o
  | none, .standalone => none

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
/-- The curve of the key, if it is one in scope. -/
def ecKeyCurve (ctx : EcCtx) (k : EcPrivateKey) : Option Curve := curveOfParams (ecKeyParams ctx k)

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
def EcKeyMust (ctx : EcCtx) (k : EcPrivateKey) : Error → Prop
  -- "version ... SHALL be set to ecPrivkeyVer1 ... one (1)"; the type is
  -- INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1), with no extension marker.
  | .unsupportedVersion => k.version ≠ 1
  -- "only the namedCurve CHOICE is permitted".
  | .algorithmParameters => ∃ p, k.parameters = some p ∧ ¬ ∃ o, OidNode p o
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

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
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
        ¬ (1 ≤ bigEndian k.privateKey ∧ bigEndian k.privateKey < c.order)) ∨
      (∃ bits, k.publicKey = some bits ∧
        EcPublicMay km (ecKeyCurve ctx k) k.privateKey bits .invalidKey)
  | e => ∃ bits, k.publicKey = some bits ∧ EcPublicMay km (ecKeyCurve ctx k) k.privateKey bits e

/-! ### RSAPrivateKey (RFC 8017 A.1.2) -/

/- RFC text (verbatim):
RFC 8017 A.1.2:
  A.1.2.  RSA Private Key Syntax

     An RSA private key should be represented with the ASN.1 type
     RSAPrivateKey:

           RSAPrivateKey ::= SEQUENCE {
               version           Version,
               modulus           INTEGER,  -- n
               publicExponent    INTEGER,  -- e
               privateExponent   INTEGER,  -- d
               prime1            INTEGER,  -- p
               prime2            INTEGER,  -- q
               exponent1         INTEGER,  -- d mod (p-1)
               exponent2         INTEGER,  -- d mod (q-1)
               coefficient       INTEGER,  -- (inverse of q) mod p
               otherPrimeInfos   OtherPrimeInfos OPTIONAL
           }

     The fields of type RSAPrivateKey have the following meanings:

     o  version is the version number, for compatibility with future
        revisions of this document.  It SHALL be 0 for this version of the
        document, unless multi-prime is used; in which case, it SHALL be
        1.

              Version ::= INTEGER { two-prime(0), multi(1) }
                 (CONSTRAINED BY
                 {-- version must be multi if otherPrimeInfos present --})

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.

     o  privateExponent is the RSA private exponent d.

     o  prime1 is the prime factor p of n.

     o  prime2 is the prime factor q of n.

     o  exponent1 is d mod (p - 1).

     o  exponent2 is d mod (q - 1).

     o  coefficient is the CRT coefficient q^(-1) mod p.

     o  otherPrimeInfos contains the information for the additional primes
        r_3, ..., r_u, in order.  It SHALL be omitted if version is 0 and
        SHALL contain at least one instance of OtherPrimeInfo if version
        is 1.

              OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo

              OtherPrimeInfo ::= SEQUENCE {
                  prime             INTEGER,  -- ri
                  exponent          INTEGER,  -- di
                  coefficient       INTEGER   -- ti
              }

     The fields of type OtherPrimeInfo have the following meanings:

     o  prime is a prime factor r_i of n, where i >= 3.

     o  exponent is d_i = d mod (r_i - 1).

     o  coefficient is the CRT coefficient t_i = (r_1 * r_2 * ... *
        r_(i-1))^(-1) mod r_i.

     Note: It is important to protect the RSA private key against both
     disclosure and modification.  Techniques for such protection are
     outside the scope of this document.  Methods for storing and
     distributing private keys and other cryptographic data are described
     in PKCS #12 and #15.

RFC 8017 3.2:
  3.2.  RSA Private Key

     For the purposes of this document, an RSA private key may have either
     of two representations.

     1.  The first representation consists of the pair (n, d), where the
         components have the following meanings:

              n       the RSA modulus, a positive integer
              d       the RSA private exponent, a positive integer

     2.  The second representation consists of a quintuple (p, q, dP, dQ,
         qInv) and a (possibly empty) sequence of triplets (r_i, d_i,
         t_i), i = 3, ..., u, one for each prime not in the quintuple,
         where the components have the following meanings:

              p      the first factor, a positive integer
              q      the second factor, a positive integer
              dP     the first factor's CRT exponent, a positive integer
              dQ     the second factor's CRT exponent, a positive integer
              qInv   the (first) CRT coefficient, a positive integer
              r_i    the i-th factor, a positive integer
              d_i    the i-th factor's CRT exponent, a positive integer
              t_i    the i-th factor's CRT coefficient, a positive integer

     In a valid RSA private key with the first representation, the RSA
     modulus n is the same as in the corresponding RSA public key and is
     the product of u distinct odd primes r_i, i = 1, 2, ..., u, where u
     >= 2.  The RSA private exponent d is a positive integer less than n
     satisfying

        e * d == 1 (mod \lambda(n)),

     where e is the corresponding RSA public exponent and \lambda(n) is
     defined as in Section 3.1.

     In a valid RSA private key with the second representation, the two
     factors p and q are the first two prime factors of the RSA modulus n
     (i.e., r_1 and r_2); the CRT exponents dP and dQ are positive
     integers less than p and q, respectively, satisfying

        e * dP == 1 (mod (p-1))

        e * dQ == 1 (mod (q-1)) ,

     and the CRT coefficient qInv is a positive integer less than p
     satisfying

        q * qInv == 1 (mod p).

     If u > 2, the representation will include one or more triplets (r_i,
     d_i, t_i), i = 3, ..., u.  The factors r_i are the additional prime
     factors of the RSA modulus n.  Each CRT exponent d_i (i = 3, ..., u)
     satisfies

        e * d_i == 1 (mod (r_i - 1)).

     Each CRT coefficient t_i (i = 3, ..., u) is a positive integer less
     than r_i satisfying

        R_i * t_i == 1 (mod r_i) ,

     where R_i = r_1 * r_2 * ... * r_(i-1).

     A recommended syntax for interchanging RSA private keys between
     implementations, which includes components from both representations,
     is given in Appendix A.1.2; an implementation's internal
     representation may differ.

     Notes:

     1.  The definition of the CRT coefficients here and the formulas that
         use them in the primitives in Section 5 generally follow Garner's
         algorithm [GARNER] (see also Algorithm 14.71 in [HANDBOOK]).
         However, for compatibility with the representations of RSA
         private keys in PKCS #1 v2.0 and previous versions, the roles of
         p and q are reversed compared to the rest of the primes.  Thus,
         the first CRT coefficient, qInv, is defined as the inverse of q
         mod p, rather than as the inverse of R_1 mod r_2, i.e., of
         p mod q.

     2.  Quisquater and Couvreur [FASTDEC] observed the benefit of
         applying the CRT to RSA operations.
-/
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

/- RFC text (verbatim):
RFC 8017 3.2:
  3.2.  RSA Private Key

     For the purposes of this document, an RSA private key may have either
     of two representations.

     1.  The first representation consists of the pair (n, d), where the
         components have the following meanings:

              n       the RSA modulus, a positive integer
              d       the RSA private exponent, a positive integer

     2.  The second representation consists of a quintuple (p, q, dP, dQ,
         qInv) and a (possibly empty) sequence of triplets (r_i, d_i,
         t_i), i = 3, ..., u, one for each prime not in the quintuple,
         where the components have the following meanings:

              p      the first factor, a positive integer
              q      the second factor, a positive integer
              dP     the first factor's CRT exponent, a positive integer
              dQ     the second factor's CRT exponent, a positive integer
              qInv   the (first) CRT coefficient, a positive integer
              r_i    the i-th factor, a positive integer
              d_i    the i-th factor's CRT exponent, a positive integer
              t_i    the i-th factor's CRT coefficient, a positive integer

     In a valid RSA private key with the first representation, the RSA
     modulus n is the same as in the corresponding RSA public key and is
     the product of u distinct odd primes r_i, i = 1, 2, ..., u, where u
     >= 2.  The RSA private exponent d is a positive integer less than n
     satisfying

        e * d == 1 (mod \lambda(n)),

     where e is the corresponding RSA public exponent and \lambda(n) is
     defined as in Section 3.1.

     In a valid RSA private key with the second representation, the two
     factors p and q are the first two prime factors of the RSA modulus n
     (i.e., r_1 and r_2); the CRT exponents dP and dQ are positive
     integers less than p and q, respectively, satisfying

        e * dP == 1 (mod (p-1))

        e * dQ == 1 (mod (q-1)) ,

     and the CRT coefficient qInv is a positive integer less than p
     satisfying

        q * qInv == 1 (mod p).

     If u > 2, the representation will include one or more triplets (r_i,
     d_i, t_i), i = 3, ..., u.  The factors r_i are the additional prime
     factors of the RSA modulus n.  Each CRT exponent d_i (i = 3, ..., u)
     satisfies

        e * d_i == 1 (mod (r_i - 1)).

     Each CRT coefficient t_i (i = 3, ..., u) is a positive integer less
     than r_i satisfying

        R_i * t_i == 1 (mod r_i) ,

     where R_i = r_1 * r_2 * ... * r_(i-1).

     A recommended syntax for interchanging RSA private keys between
     implementations, which includes components from both representations,
     is given in Appendix A.1.2; an implementation's internal
     representation may differ.

     Notes:

     1.  The definition of the CRT coefficients here and the formulas that
         use them in the primitives in Section 5 generally follow Garner's
         algorithm [GARNER] (see also Algorithm 14.71 in [HANDBOOK]).
         However, for compatibility with the representations of RSA
         private keys in PKCS #1 v2.0 and previous versions, the roles of
         p and q are reversed compared to the rest of the primes.  Thus,
         the first CRT coefficient, qInv, is defined as the inverse of q
         mod p, rather than as the inverse of R_1 mod r_2, i.e., of
         p mod q.

     2.  Quisquater and Couvreur [FASTDEC] observed the benefit of
         applying the CRT to RSA operations.
-/
/-- A decoder may check the key against RFC 8017 Section 3.2; the RFC does
not require a receiver to. -/
def RsaKeyMay (k : RsaPrivateKey) : Error → Prop
  | .invalidKey => ¬ k.MathValid
  | _ => False

/- RFC text (verbatim):
RFC 8017 A.1:
  A.1.  RSA Key Representation

     This section defines ASN.1 object identifiers for RSA public and
     private keys and defines the types RSAPublicKey and RSAPrivateKey.
     The intended application of these definitions includes X.509
     certificates, PKCS #8 [RFC5958], and PKCS #12 [RFC7292].

     The object identifier rsaEncryption identifies RSA public and private
     keys as defined in Appendices A.1.1 and A.1.2.  The parameters field
     has associated with this OID in a value of type AlgorithmIdentifier
     SHALL have a value of type NULL.

        rsaEncryption    OBJECT IDENTIFIER ::= { pkcs-1 1 }

     The definitions in this section have been extended to support multi-
     prime RSA, but they are backward compatible with previous versions.

RFC 8446 4.2.3:
  4.2.3.  Signature Algorithms

     TLS 1.3 provides two extensions for indicating which signature
     algorithms may be used in digital signatures.  The
     "signature_algorithms_cert" extension applies to signatures in
     certificates, and the "signature_algorithms" extension, which
     originally appeared in TLS 1.2, applies to signatures in
     CertificateVerify messages.  The keys found in certificates MUST also
     be of appropriate type for the signature algorithms they are used
     with.  This is a particular issue for RSA keys and PSS signatures, as
     described below.  If no "signature_algorithms_cert" extension is
     present, then the "signature_algorithms" extension also applies to
     signatures appearing in certificates.  Clients which desire the
     server to authenticate itself via a certificate MUST send the
     "signature_algorithms" extension.  If a server is authenticating via
     a certificate and the client has not sent a "signature_algorithms"
     extension, then the server MUST abort the handshake with a
     "missing_extension" alert (see Section 9.2).

     The "signature_algorithms_cert" extension was added to allow
     implementations which supported different sets of algorithms for
     certificates and in TLS itself to clearly signal their capabilities.
     TLS 1.2 implementations SHOULD also process this extension.
     Implementations which have the same policy in both cases MAY omit the
     "signature_algorithms_cert" extension.

     The "extension_data" field of these extensions contains a
     SignatureSchemeList value:

        enum {
            /* RSASSA-PKCS1-v1_5 algorithms */
            rsa_pkcs1_sha256(0x0401),
            rsa_pkcs1_sha384(0x0501),
            rsa_pkcs1_sha512(0x0601),

            /* ECDSA algorithms */
            ecdsa_secp256r1_sha256(0x0403),
            ecdsa_secp384r1_sha384(0x0503),
            ecdsa_secp521r1_sha512(0x0603),

            /* RSASSA-PSS algorithms with public key OID rsaEncryption */
            rsa_pss_rsae_sha256(0x0804),
            rsa_pss_rsae_sha384(0x0805),
            rsa_pss_rsae_sha512(0x0806),

            /* EdDSA algorithms */
            ed25519(0x0807),
            ed448(0x0808),

            /* RSASSA-PSS algorithms with public key OID RSASSA-PSS */
            rsa_pss_pss_sha256(0x0809),
            rsa_pss_pss_sha384(0x080a),
            rsa_pss_pss_sha512(0x080b),

            /* Legacy algorithms */
            rsa_pkcs1_sha1(0x0201),
            ecdsa_sha1(0x0203),

            /* Reserved Code Points */
            private_use(0xFE00..0xFFFF),
            (0xFFFF)
        } SignatureScheme;

        struct {
            SignatureScheme supported_signature_algorithms<2..2^16-2>;
        } SignatureSchemeList;

     Note: This enum is named "SignatureScheme" because there is already a
     "SignatureAlgorithm" type in TLS 1.2, which this replaces.  We use
     the term "signature algorithm" throughout the text.

     Each SignatureScheme value lists a single signature algorithm that
     the client is willing to verify.  The values are indicated in
     descending order of preference.  Note that a signature algorithm
     takes as input an arbitrary-length message, rather than a digest.
     Algorithms which traditionally act on a digest should be defined in
     TLS to first hash the input with a specified hash algorithm and then
     proceed as usual.  The code point groups listed above have the
     following meanings:

     RSASSA-PKCS1-v1_5 algorithms:  Indicates a signature algorithm using
        RSASSA-PKCS1-v1_5 [RFC8017] with the corresponding hash algorithm
        as defined in [SHS].  These values refer solely to signatures
        which appear in certificates (see Section 4.4.2.2) and are not
        defined for use in signed TLS handshake messages, although they
        MAY appear in "signature_algorithms" and
        "signature_algorithms_cert" for backward compatibility with
        TLS 1.2.

     ECDSA algorithms:  Indicates a signature algorithm using ECDSA
        [ECDSA], the corresponding curve as defined in ANSI X9.62 [ECDSA]
        and FIPS 186-4 [DSS], and the corresponding hash algorithm as
        defined in [SHS].  The signature is represented as a DER-encoded
        [X690] ECDSA-Sig-Value structure.

     RSASSA-PSS RSAE algorithms:  Indicates a signature algorithm using
        RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
        used in the mask generation function and the digest being signed
        are both the corresponding hash algorithm as defined in [SHS].
        The length of the Salt MUST be equal to the length of the output
        of the digest algorithm.  If the public key is carried in an X.509
        certificate, it MUST use the rsaEncryption OID [RFC5280].

     EdDSA algorithms:  Indicates a signature algorithm using EdDSA as
        defined in [RFC8032] or its successors.  Note that these
        correspond to the "PureEdDSA" algorithms and not the "prehash"
        variants.

     RSASSA-PSS PSS algorithms:  Indicates a signature algorithm using
        RSASSA-PSS [RFC8017] with mask generation function 1.  The digest
        used in the mask generation function and the digest being signed
        are both the corresponding hash algorithm as defined in [SHS].
        The length of the Salt MUST be equal to the length of the digest
        algorithm.  If the public key is carried in an X.509 certificate,
        it MUST use the RSASSA-PSS OID [RFC5756].  When used in
        certificate signatures, the algorithm parameters MUST be DER
        encoded.  If the corresponding public key's parameters are
        present, then the parameters in the signature MUST be identical to
        those in the public key.

     Legacy algorithms:  Indicates algorithms which are being deprecated
        because they use algorithms with known weaknesses, specifically
        SHA-1 which is used in this context with either (1) RSA using
        RSASSA-PKCS1-v1_5 or (2) ECDSA.  These values refer solely to
        signatures which appear in certificates (see Section 4.4.2.2) and
        are not defined for use in signed TLS handshake messages, although
        they MAY appear in "signature_algorithms" and
        "signature_algorithms_cert" for backward compatibility with
        TLS 1.2.  Endpoints SHOULD NOT negotiate these algorithms but are
        permitted to do so solely for backward compatibility.  Clients
        offering these values MUST list them as the lowest priority
        (listed after all other algorithms in SignatureSchemeList).
        TLS 1.3 servers MUST NOT offer a SHA-1 signed certificate unless
        no valid certificate chain can be produced without it (see
        Section 4.4.2.2).

     The signatures on certificates that are self-signed or certificates
     that are trust anchors are not validated, since they begin a
     certification path (see [RFC5280], Section 3.2).  A certificate that
     begins a certification path MAY use a signature algorithm that is not
     advertised as being supported in the "signature_algorithms"
     extension.

     Note that TLS 1.2 defines this extension differently.  TLS 1.3
     implementations willing to negotiate TLS 1.2 MUST behave in
     accordance with the requirements of [RFC5246] when negotiating that
     version.  In particular:

     -  TLS 1.2 ClientHellos MAY omit this extension.

     -  In TLS 1.2, the extension contained hash/signature pairs.  The
        pairs are encoded in two octets, so SignatureScheme values have
        been allocated to align with TLS 1.2's encoding.  Some legacy
        pairs are left unallocated.  These algorithms are deprecated as of
        TLS 1.3.  They MUST NOT be offered or negotiated by any
        implementation.  In particular, MD5 [SLOTH], SHA-224, and DSA
        MUST NOT be used.

     -  ECDSA signature schemes align with TLS 1.2's ECDSA hash/signature
        pairs.  However, the old semantics did not constrain the signing
        curve.  If TLS 1.2 is negotiated, implementations MUST be prepared
        to accept a signature that uses any curve that they advertised in
        the "supported_groups" extension.

     -  Implementations that advertise support for RSASSA-PSS (which is
        mandatory in TLS 1.3) MUST be prepared to accept a signature using
        that scheme even when TLS 1.2 is negotiated.  In TLS 1.2,
        RSASSA-PSS is used with RSA cipher suites.

RFC 8017 3.1:
  3.1.  RSA Public Key

     For the purposes of this document, an RSA public key consists of two
     components:

           n        the RSA modulus, a positive integer
           e        the RSA public exponent, a positive integer

     In a valid RSA public key, the RSA modulus n is a product of u
     distinct odd primes r_i, i = 1, 2, ..., u, where u >= 2, and the RSA
     public exponent e is an integer between 3 and n - 1 satisfying
     GCD(e,\lambda(n)) = 1, where \lambda(n) = LCM(r_1 - 1, ..., r_u - 1).
     By convention, the first two primes r_1 and r_2 may also be denoted p
     and q, respectively.

     A recommended syntax for interchanging RSA public keys between
     implementations is given in Appendix A.1.1; an implementation's
     internal representation may differ.
-/
/-- RFC 8017 A.1: rsaEncryption "identifies RSA public and private keys as
defined in Appendices A.1.1 and A.1.2", so the publicKey of an rsaEncryption
OneAsymmetricKey is an RSAPublicKey in a whole number of octets. The same
holds for id-RSASSA-PSS keys: RFC 8446 Section 4.2.3 names "RSASSA-PSS
algorithms with public key OID RSASSA-PSS". RFC 8017 Section 3.1 defines one
RSA public key form. The contents are read as BER (see the header). -/
def RsaPubOfBits (bits : List Bool) (pk : RsaPublicKey) : Prop :=
  bits.length % 8 = 0 ∧ ∃ t, NodeEncodes .ber t (bitsToBytes bits) ∧ RsaPublicKeyTlv t pk

/-! ### CurvePrivateKey (RFC 8410 Section 7) -/

/- RFC text (verbatim):
RFC 8410 7:
  7.  Private Key Format

     "Asymmetric Key Packages" [RFC5958] describes how to encode a private
     key in a structure that both identifies what algorithm the private
     key is for and allows for the public key and additional attributes
     about the key to be included as well.  For illustration, the ASN.1
     structure OneAsymmetricKey is replicated below.  The algorithm-
     specific details of how a private key is encoded are left for the
     document describing the algorithm itself.

     OneAsymmetricKey ::= SEQUENCE {
        version Version,
        privateKeyAlgorithm PrivateKeyAlgorithmIdentifier,
        privateKey PrivateKey,
        attributes [0] IMPLICIT Attributes OPTIONAL,
        ...,
        [[2: publicKey [1] IMPLICIT PublicKey OPTIONAL ]],
        ...
     }

     PrivateKey ::= OCTET STRING

     PublicKey ::= BIT STRING

     For the keys defined in this document, the private key is always an
     opaque byte sequence.  The ASN.1 type CurvePrivateKey is defined in
     this document to hold the byte sequence.  Thus, when encoding a
     OneAsymmetricKey object, the private key is wrapped in a
     CurvePrivateKey object and wrapped by the OCTET STRING of the
     "privateKey" field.

     CurvePrivateKey ::= OCTET STRING

     To encode an EdDSA, X25519, or X448 private key, the "privateKey"
     field will hold the encoded private key.  The "privateKeyAlgorithm"
     field uses the AlgorithmIdentifier structure.  The structure is
     encoded as defined above.  If present, the "publicKey" field will
     hold the encoded key as defined in [RFC7748] and [RFC8032].

     The following is an example of a private key encoded using the
     textual encoding defined in [RFC7468].

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The following example, in addition to encoding the private key, has
     an attribute included as well as the public key.  As with the prior
     example, the textual encoding defined in [RFC7468] is used.

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY------

     NOTE: There exist some private key import functions that have not
     picked up the new ASN.1 structure OneAsymmetricKey that is defined in
     [RFC7748].  This means that they will not accept a private key
     structure that contains the public key field.  This means a balancing
     act needs to be done between being able to do a consistency check on
     the key pair and widest ability to import the key.
-/
def CurveKeyMust (a : CurveAlg) (key : Bytes) : Error → Prop
  | .privateKeyLength => key.length ≠ a.keyLength
  | _ => False

/- RFC text (verbatim):
RFC 8410 7:
  7.  Private Key Format

     "Asymmetric Key Packages" [RFC5958] describes how to encode a private
     key in a structure that both identifies what algorithm the private
     key is for and allows for the public key and additional attributes
     about the key to be included as well.  For illustration, the ASN.1
     structure OneAsymmetricKey is replicated below.  The algorithm-
     specific details of how a private key is encoded are left for the
     document describing the algorithm itself.

     OneAsymmetricKey ::= SEQUENCE {
        version Version,
        privateKeyAlgorithm PrivateKeyAlgorithmIdentifier,
        privateKey PrivateKey,
        attributes [0] IMPLICIT Attributes OPTIONAL,
        ...,
        [[2: publicKey [1] IMPLICIT PublicKey OPTIONAL ]],
        ...
     }

     PrivateKey ::= OCTET STRING

     PublicKey ::= BIT STRING

     For the keys defined in this document, the private key is always an
     opaque byte sequence.  The ASN.1 type CurvePrivateKey is defined in
     this document to hold the byte sequence.  Thus, when encoding a
     OneAsymmetricKey object, the private key is wrapped in a
     CurvePrivateKey object and wrapped by the OCTET STRING of the
     "privateKey" field.

     CurvePrivateKey ::= OCTET STRING

     To encode an EdDSA, X25519, or X448 private key, the "privateKey"
     field will hold the encoded private key.  The "privateKeyAlgorithm"
     field uses the AlgorithmIdentifier structure.  The structure is
     encoded as defined above.  If present, the "publicKey" field will
     hold the encoded key as defined in [RFC7748] and [RFC8032].

     The following is an example of a private key encoded using the
     textual encoding defined in [RFC7468].

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The following example, in addition to encoding the private key, has
     an attribute included as well as the public key.  As with the prior
     example, the textual encoding defined in [RFC7468] is used.

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY------

     NOTE: There exist some private key import functions that have not
     picked up the new ASN.1 structure OneAsymmetricKey that is defined in
     [RFC7748].  This means that they will not accept a private key
     structure that contains the public key field.  This means a balancing
     act needs to be done between being able to do a consistency check on
     the key pair and widest ability to import the key.
-/
/-- RFC 8410 Section 7: publicKey "will hold the encoded key as defined in
[RFC7748] and [RFC8032]": whole octets of the algorithm's length. -/
def CurvePublicMust (a : CurveAlg) (bits : List Bool) : Error → Prop
  | .publicKeyFormat => bits.length ≠ 8 * a.publicKeyLength
  | _ => False

/- RFC text (verbatim):
RFC 8410 7:
  7.  Private Key Format

     "Asymmetric Key Packages" [RFC5958] describes how to encode a private
     key in a structure that both identifies what algorithm the private
     key is for and allows for the public key and additional attributes
     about the key to be included as well.  For illustration, the ASN.1
     structure OneAsymmetricKey is replicated below.  The algorithm-
     specific details of how a private key is encoded are left for the
     document describing the algorithm itself.

     OneAsymmetricKey ::= SEQUENCE {
        version Version,
        privateKeyAlgorithm PrivateKeyAlgorithmIdentifier,
        privateKey PrivateKey,
        attributes [0] IMPLICIT Attributes OPTIONAL,
        ...,
        [[2: publicKey [1] IMPLICIT PublicKey OPTIONAL ]],
        ...
     }

     PrivateKey ::= OCTET STRING

     PublicKey ::= BIT STRING

     For the keys defined in this document, the private key is always an
     opaque byte sequence.  The ASN.1 type CurvePrivateKey is defined in
     this document to hold the byte sequence.  Thus, when encoding a
     OneAsymmetricKey object, the private key is wrapped in a
     CurvePrivateKey object and wrapped by the OCTET STRING of the
     "privateKey" field.

     CurvePrivateKey ::= OCTET STRING

     To encode an EdDSA, X25519, or X448 private key, the "privateKey"
     field will hold the encoded private key.  The "privateKeyAlgorithm"
     field uses the AlgorithmIdentifier structure.  The structure is
     encoded as defined above.  If present, the "publicKey" field will
     hold the encoded key as defined in [RFC7748] and [RFC8032].

     The following is an example of a private key encoded using the
     textual encoding defined in [RFC7468].

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The following example, in addition to encoding the private key, has
     an attribute included as well as the public key.  As with the prior
     example, the textual encoding defined in [RFC7468] is used.

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY------

     NOTE: There exist some private key import functions that have not
     picked up the new ASN.1 structure OneAsymmetricKey that is defined in
     [RFC7748].  This means that they will not accept a private key
     structure that contains the public key field.  This means a balancing
     act needs to be done between being able to do a consistency check on
     the key pair and widest ability to import the key.
-/
/-- RFC 8410 Section 7 note: a receiver may "do a consistency check on the key
pair". -/
def CurvePublicMay (km : KeyMath) (a : CurveAlg) (priv : Bytes) (bits : List Bool) :
    Error → Prop
  | .inconsistentKeyPair =>
      bits.length = 8 * a.publicKeyLength ∧ ¬ km.pairMatches (.curve a) priv (bitsToBytes bits)
  | _ => False

/-! ### OneAsymmetricKey (RFC 5958 Section 2) -/

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
def oakOuterCurve (k : RawOak) : Option Curve := curveOfParams k.privateKeyAlgorithm.parameters

/- RFC text (verbatim):
RFC 5915 4:
  4.  Other Considerations

     When generating a transfer encoding, generators SHOULD use
     Distinguished Encoding Rules (DER) [X.690] and receivers SHOULD be
     prepared to handle Basic Encoding Rules (BER) [X.690] and DER
     [X.690].

     Section 1 described a format for transporting EC private keys (i.e.,
     converting ECPrivateKey to PrivateKeyInfo [PKCS#8]); however, this
     format can also be used for local storage.

     Local storage of an unencrypted ECPrivateKey object is out of scope
     of this document.  However, one popular format uses the .pem file
     extension.  It is the PEM encoding, which is the Base64 encoding (see
     Section 4 of [RFC4648]), of the DER-encoded ECPrivateKey object that
     is sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----

     Another local storage format uses the .der file extension.  In this
     case, it is a DER [X.690] encoding of the ECPrivateKey object.

     Local storage of an encrypted ECPrivateKey object is out of scope of
     this document.  However, ECPrivateKey should be the format for the
     plaintext key being encrypted.  DER [X.690] encoding the ECPrivateKey
     will promote interoperability if the key is encrypted for transport
     to another party.  PEM encoding the DER-encoded ECPrivateKey is
     common; "Proc-Type:" and "DEK-INFO:" fields [RFC1421] followed by the
     DER-encoded ECPrivateKey are sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----
-/
/-- RFC 5915 Section 4 for an ECPrivateKey inside privateKey: "generators
SHOULD use Distinguished Encoding Rules (DER) [X.690] and receivers SHOULD be
prepared to handle Basic Encoding Rules (BER) [X.690] and DER [X.690]", so a
receiver may reject an inner ECPrivateKey that is BER but not DER. -/
def EcInnerDer (b : Bytes) : Prop := ∃ t ek, NodeEncodes .der t b ∧ EcPrivateKeyTlv .der t ek

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 5958 5:
  5.  Other Private-Key Format Considerations

     This document defines the syntax and the semantics for a content type
     that exchanges asymmetric private keys.  There are two other formats
     that have been used for the transport of asymmetric private keys:

     - Personal Information Exchange (PFX) Syntax Standard [P12], which is
       more commonly referred to as PKCS #12 or simply P12, is a transfer
       syntax for personal identity information, including private keys,
       certificates, miscellaneous secrets, and extensions.
       OneAsymmetricKey, PrivateKeyInfo, and EncryptedPrivateKeyInfo can
       be carried in a P12 message.  The private key information,
       OneAsymmetricKey and PrivateKeyInfo, are carried in the P12 keyBag
       BAG-TYPE.  EncryptedPrivateKeyInfo is carried in the P12
       pkcs8ShroudedKeyBag BAG-TYPE.  In current implementations, the file
       extensions .pfx and .p12 can be used interchangeably.

     - Microsoft's private-key proprietary transfer syntax.  The .pvk file
       extension is used for local storage.

     The .pvk and .p12/.pfx formats are not interchangeable; however,
     conversion tools exist to convert from one format to another.

     To extract the private-key information from the AsymmetricKeyPackage,
     the encapsulating layers need to be removed.  At a minimum, the outer
     ContentInfo [RFC5652] layer needs to be removed.  If the
     AsymmetricKeyPackage is encapsulated in a SignedData [RFC5652], then
     the SignedData and EncapsulatedContentInfo layers [RFC5652] also need
     to be removed.  The same is true for EnvelopedData, EncryptedData,
     and AuthenticatedData all from [RFC5652] as well as AuthEnvelopedData
     from [RFC5083].  Once all the outer layers are removed, there are as
     many sets of private-key information as there are OneAsymmetricKey
     structures.  OneAsymmetricKey and PrivateKeyInfo are the same
     structure; therefore, either can be saved as a .p8 file or copied in
     to the P12 KeyBag BAG-TYPE.  Removing encapsulating security layers
     will invalidate any signature and may expose the key to unauthorized
     disclosure.

     .p8 files are sometimes PEM-encoded.  When .p8 files are PEM encoded
     they use the .pem file extension.  PEM encoding is either the Base64
     encoding, from Section 4 of [RFC4648], of the DER-encoded
     EncryptedPrivateKeyInfo sandwiched between:

     -----BEGIN ENCRYPTED PRIVATE KEY-----
     -----END ENCRYPTED PRIVATE KEY-----

     or the Base64 encoding, see Section 4 of [RFC4648], of the DER-
     encoded PrivateKeyInfo sandwiched between:

     -----BEGIN PRIVATE KEY-----
     -----END PRIVATE KEY-----
-/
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

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 5958 5:
  5.  Other Private-Key Format Considerations

     This document defines the syntax and the semantics for a content type
     that exchanges asymmetric private keys.  There are two other formats
     that have been used for the transport of asymmetric private keys:

     - Personal Information Exchange (PFX) Syntax Standard [P12], which is
       more commonly referred to as PKCS #12 or simply P12, is a transfer
       syntax for personal identity information, including private keys,
       certificates, miscellaneous secrets, and extensions.
       OneAsymmetricKey, PrivateKeyInfo, and EncryptedPrivateKeyInfo can
       be carried in a P12 message.  The private key information,
       OneAsymmetricKey and PrivateKeyInfo, are carried in the P12 keyBag
       BAG-TYPE.  EncryptedPrivateKeyInfo is carried in the P12
       pkcs8ShroudedKeyBag BAG-TYPE.  In current implementations, the file
       extensions .pfx and .p12 can be used interchangeably.

     - Microsoft's private-key proprietary transfer syntax.  The .pvk file
       extension is used for local storage.

     The .pvk and .p12/.pfx formats are not interchangeable; however,
     conversion tools exist to convert from one format to another.

     To extract the private-key information from the AsymmetricKeyPackage,
     the encapsulating layers need to be removed.  At a minimum, the outer
     ContentInfo [RFC5652] layer needs to be removed.  If the
     AsymmetricKeyPackage is encapsulated in a SignedData [RFC5652], then
     the SignedData and EncapsulatedContentInfo layers [RFC5652] also need
     to be removed.  The same is true for EnvelopedData, EncryptedData,
     and AuthenticatedData all from [RFC5652] as well as AuthEnvelopedData
     from [RFC5083].  Once all the outer layers are removed, there are as
     many sets of private-key information as there are OneAsymmetricKey
     structures.  OneAsymmetricKey and PrivateKeyInfo are the same
     structure; therefore, either can be saved as a .p8 file or copied in
     to the P12 KeyBag BAG-TYPE.  Removing encapsulating security layers
     will invalidate any signature and may expose the key to unauthorized
     disclosure.

     .p8 files are sometimes PEM-encoded.  When .p8 files are PEM encoded
     they use the .pem file extension.  PEM encoding is either the Base64
     encoding, from Section 4 of [RFC4648], of the DER-encoded
     EncryptedPrivateKeyInfo sandwiched between:

     -----BEGIN ENCRYPTED PRIVATE KEY-----
     -----END ENCRYPTED PRIVATE KEY-----

     or the Base64 encoding, see Section 4 of [RFC4648], of the DER-
     encoded PrivateKeyInfo sandwiched between:

     -----BEGIN PRIVATE KEY-----
     -----END PRIVATE KEY-----

RFC 8410 7:
  7.  Private Key Format

     "Asymmetric Key Packages" [RFC5958] describes how to encode a private
     key in a structure that both identifies what algorithm the private
     key is for and allows for the public key and additional attributes
     about the key to be included as well.  For illustration, the ASN.1
     structure OneAsymmetricKey is replicated below.  The algorithm-
     specific details of how a private key is encoded are left for the
     document describing the algorithm itself.

     OneAsymmetricKey ::= SEQUENCE {
        version Version,
        privateKeyAlgorithm PrivateKeyAlgorithmIdentifier,
        privateKey PrivateKey,
        attributes [0] IMPLICIT Attributes OPTIONAL,
        ...,
        [[2: publicKey [1] IMPLICIT PublicKey OPTIONAL ]],
        ...
     }

     PrivateKey ::= OCTET STRING

     PublicKey ::= BIT STRING

     For the keys defined in this document, the private key is always an
     opaque byte sequence.  The ASN.1 type CurvePrivateKey is defined in
     this document to hold the byte sequence.  Thus, when encoding a
     OneAsymmetricKey object, the private key is wrapped in a
     CurvePrivateKey object and wrapped by the OCTET STRING of the
     "privateKey" field.

     CurvePrivateKey ::= OCTET STRING

     To encode an EdDSA, X25519, or X448 private key, the "privateKey"
     field will hold the encoded private key.  The "privateKeyAlgorithm"
     field uses the AlgorithmIdentifier structure.  The structure is
     encoded as defined above.  If present, the "publicKey" field will
     hold the encoded key as defined in [RFC7748] and [RFC8032].

     The following is an example of a private key encoded using the
     textual encoding defined in [RFC7468].

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The following example, in addition to encoding the private key, has
     an attribute included as well as the public key.  As with the prior
     example, the textual encoding defined in [RFC7468] is used.

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY------

     NOTE: There exist some private key import functions that have not
     picked up the new ASN.1 structure OneAsymmetricKey that is defined in
     [RFC7748].  This means that they will not accept a private key
     structure that contains the public key field.  This means a balancing
     act needs to be done between being able to do a consistency check on
     the key pair and widest ability to import the key.
-/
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
        NodeEncodes .ber t k.privateKey ∧ RsaPrivateKeyTlv t rk ∧
        (pk.modulus ≠ rk.modulus ∨ pk.publicExponent ≠ rk.publicExponent))
  | .ec _ =>
      LayerMay .ber (EcPrivateKeyTlv .ber) (EcKeyMay km (.inPkcs8 k.privateKeyAlgorithm.parameters)) k.privateKey e ∨
      ((e = .tlv ∨ e = .asn1) ∧ (∃ t ek, NodeEncodes .ber t k.privateKey ∧ EcPrivateKeyTlv .ber t ek) ∧
        ¬ EcInnerDer k.privateKey) ∨
      (∃ bits t ek, k.publicKey = some bits ∧ NodeEncodes .ber t k.privateKey ∧ EcPrivateKeyTlv .ber t ek ∧
        EcPublicMay km (oakOuterCurve k) ek.privateKey bits e)
  | .curve a =>
      ∃ bits t key, k.publicKey = some bits ∧ NodeEncodes .ber t k.privateKey ∧
        OctetStr .ber .universal 4 t key ∧ CurvePublicMay km a key bits e
  | .unknown => False

/-! ## 8. Meanings -/

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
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

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 8017 A.1.1:
  A.1.1.  RSA Public Key Syntax

     An RSA public key should be represented with the ASN.1 type
     RSAPublicKey:

           RSAPublicKey ::= SEQUENCE {
               modulus           INTEGER,  -- n
               publicExponent    INTEGER   -- e
           }

     The fields of type RSAPublicKey have the following meanings:

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.
-/
/-- The publicKey field read as an RSAPublicKey. -/
def RsaPubField (k : RawOak) (pub : Option RsaPublicKey) : Prop :=
  match k.publicKey, pub with
  | none, none => True
  | some bits, some pk => RsaPubOfBits bits pk
  | _, _ => False

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 5958 5:
  5.  Other Private-Key Format Considerations

     This document defines the syntax and the semantics for a content type
     that exchanges asymmetric private keys.  There are two other formats
     that have been used for the transport of asymmetric private keys:

     - Personal Information Exchange (PFX) Syntax Standard [P12], which is
       more commonly referred to as PKCS #12 or simply P12, is a transfer
       syntax for personal identity information, including private keys,
       certificates, miscellaneous secrets, and extensions.
       OneAsymmetricKey, PrivateKeyInfo, and EncryptedPrivateKeyInfo can
       be carried in a P12 message.  The private key information,
       OneAsymmetricKey and PrivateKeyInfo, are carried in the P12 keyBag
       BAG-TYPE.  EncryptedPrivateKeyInfo is carried in the P12
       pkcs8ShroudedKeyBag BAG-TYPE.  In current implementations, the file
       extensions .pfx and .p12 can be used interchangeably.

     - Microsoft's private-key proprietary transfer syntax.  The .pvk file
       extension is used for local storage.

     The .pvk and .p12/.pfx formats are not interchangeable; however,
     conversion tools exist to convert from one format to another.

     To extract the private-key information from the AsymmetricKeyPackage,
     the encapsulating layers need to be removed.  At a minimum, the outer
     ContentInfo [RFC5652] layer needs to be removed.  If the
     AsymmetricKeyPackage is encapsulated in a SignedData [RFC5652], then
     the SignedData and EncapsulatedContentInfo layers [RFC5652] also need
     to be removed.  The same is true for EnvelopedData, EncryptedData,
     and AuthenticatedData all from [RFC5652] as well as AuthEnvelopedData
     from [RFC5083].  Once all the outer layers are removed, there are as
     many sets of private-key information as there are OneAsymmetricKey
     structures.  OneAsymmetricKey and PrivateKeyInfo are the same
     structure; therefore, either can be saved as a .p8 file or copied in
     to the P12 KeyBag BAG-TYPE.  Removing encapsulating security layers
     will invalidate any signature and may expose the key to unauthorized
     disclosure.

     .p8 files are sometimes PEM-encoded.  When .p8 files are PEM encoded
     they use the .pem file extension.  PEM encoding is either the Base64
     encoding, from Section 4 of [RFC4648], of the DER-encoded
     EncryptedPrivateKeyInfo sandwiched between:

     -----BEGIN ENCRYPTED PRIVATE KEY-----
     -----END ENCRYPTED PRIVATE KEY-----

     or the Base64 encoding, see Section 4 of [RFC4648], of the DER-
     encoded PrivateKeyInfo sandwiched between:

     -----BEGIN PRIVATE KEY-----
     -----END PRIVATE KEY-----
-/
/-- The key material of `k`. The privateKeyAlgorithm parameters follow the
outer rules `r`; the inner encodings are read as BER (see the header). -/
def MaterialOf (r : Rules) (k : RawOak) : KeyMaterial → Prop
  | .rsa key pub =>
      classify k.privateKeyAlgorithm.algorithm = .rsa ∧
      (∃ t, NodeEncodes .ber t k.privateKey ∧ RsaPrivateKeyTlv t key) ∧ RsaPubField k pub
  | .rsaPss params key pub =>
      classify k.privateKeyAlgorithm.algorithm = .rsaPss ∧
      (match params with
        | none => k.privateKeyAlgorithm.parameters = none
        | some pp => ∃ p, k.privateKeyAlgorithm.parameters = some p ∧ PssParamsTlv r p pp) ∧
      (∃ t, NodeEncodes .ber t k.privateKey ∧ RsaPrivateKeyTlv t key) ∧ RsaPubField k pub
  | .ec alg c key =>
      classify k.privateKeyAlgorithm.algorithm = .ec alg ∧ oakOuterCurve k = some c ∧
      ∃ t, NodeEncodes .ber t k.privateKey ∧ EcPrivateKeyTlv .ber t key
  | .curve a priv pub =>
      classify k.privateKeyAlgorithm.algorithm = .curve a ∧
      (∃ t, NodeEncodes .ber t k.privateKey ∧ OctetStr .ber .universal 4 t priv) ∧
      pub = k.publicKey.map bitsToBytes
  | .other =>
      classify k.privateKeyAlgorithm.algorithm = .unknown ∨
      ((∃ x, classify k.privateKeyAlgorithm.algorithm = .ec x) ∧
        OtherNamedCurve k.privateKeyAlgorithm.parameters)

/- RFC text (verbatim):
RFC 8017 B.1:
  B.1.  Hash Functions

     Hash functions are used in the operations contained in Sections 7 and
     9.  Hash functions are deterministic, meaning that the output is
     completely determined by the input.  Hash functions take octet
     strings of variable length and generate fixed-length octet strings.
     The hash functions used in the operations contained in Sections 7 and
     9 should generally be collision-resistant.  This means that it is
     infeasible to find two distinct inputs to the hash function that
     produce the same output.  A collision-resistant hash function also
     has the desirable property of being one-way; this means that given an
     output, it is infeasible to find an input whose hash is the specified
     output.  In addition to the requirements, the hash function should
     yield a mask generation function (Appendix B.2) with pseudorandom
     output.

     Nine hash functions are given as examples for the encoding methods in
     this document: MD2 [RFC1319] (which was retired by [RFC6149]), MD5
     [RFC1321], SHA-1, SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224,
     and SHA-512/256 [SHS].  For the RSAES-OAEP encryption scheme and
     EMSA-PSS encoding method, only SHA-1, SHA-224, SHA-256, SHA-384, SHA-
     512, SHA-512/224, and SHA-512/256 are RECOMMENDED.  For the EMSA-
     PKCS1-v1_5 encoding method, SHA-224, SHA-256, SHA-384, SHA-512, SHA-
     512/224, and SHA-512/256 are RECOMMENDED for new applications.  MD2,
     MD5, and SHA-1 are recommended only for compatibility with existing
     applications based on PKCS #1 v1.5.

     The object identifiers id-md2, id-md5, id-sha1, id-sha224, id-sha256,
     id-sha384, id-sha512, id-sha512/224, and id-sha512/256 identify the
     respective hash functions:

         id-md2      OBJECT IDENTIFIER ::= {
             iso (1) member-body (2) us (840) rsadsi (113549)
             digestAlgorithm (2) 2
         }

         id-md5      OBJECT IDENTIFIER ::= {
             iso (1) member-body (2) us (840) rsadsi (113549)
             digestAlgorithm (2) 5
         }

         id-sha1    OBJECT IDENTIFIER ::= {
             iso(1) identified-organization(3) oiw(14) secsig(3)
              algorithms(2) 26
         }

         id-sha224    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 4
         }

         id-sha256    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 1
         }

         id-sha384    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 2
         }

         id-sha512    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 3
         }

         id-sha512-224    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 5
         }

         id-sha512-256    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 6
         }

     The parameters field associated with these OIDs in a value of type
     AlgorithmIdentifier SHALL have a value of type NULL.

     The parameters field associated with id-md2 and id-md5 in a value of
     type AlgorithmIdentifier shall have a value of type NULL.

     The parameters field associated with id-sha1, id-sha224, id-sha256,
     id-sha384, id-sha512, id-sha512/224, and id-sha512/256 should
     generally be omitted, but if present, it shall have a value of type
     NULL.

     This is to align with the definitions originally promulgated by NIST.
     For the SHA algorithms, implementations MUST accept
     AlgorithmIdentifier values both without parameters and with NULL
     parameters.

     Exception: When formatting the DigestInfoValue in EMSA-PKCS1-v1_5
     (see Section 9.2), the parameters field associated with id-sha1,
     id-sha224, id-sha256, id-sha384, id-sha512, id-sha512/224, and
     id-sha512/256 shall have a value of type NULL.  This is to maintain
     compatibility with existing implementations and with the numeric
     information values already published for EMSA-PKCS1-v1_5, which are
     also reflected in IEEE 1363a [IEEE1363A].

     Note: Version 1.5 of PKCS #1 also allowed for the use of MD4 in
     signature schemes.  The cryptanalysis of MD4 has progressed
     significantly in the intervening years.  For example, Dobbertin [MD4]
     demonstrated how to find collisions for MD4 and that the first two
     rounds of MD4 are not one-way [MD4FIRST].  Because of these results
     and others (e.g., [MD4LAST]), MD4 is NOT RECOMMENDED.

     Further advances have been made in the cryptanalysis of MD2 and MD5,
     especially after the findings of Stevens et al.  [PREFIX] on chosen-

     prefix collisions on MD5.  MD2 and MD5 should be considered
     cryptographically broken and removed from existing applications.
     This version of the standard supports MD2 and MD5 just for backwards-
     compatibility reasons.

     There have also been advances in the cryptanalysis of SHA-1.
     Particularly, the results of Wang et al.  [SHA1CRYPT] (which have
     been independently verified by M.  Cochran in his analysis [COCHRAN])
     on using a differential path to find collisions in SHA-1, which
     conclude that the security strength of the SHA-1 hashing algorithm is
     significantly reduced.  However, this reduction is not significant
     enough to warrant the removal of SHA-1 from existing applications,
     but its usage is only recommended for backwards-compatibility
     reasons.

     To address these concerns, only SHA-224, SHA-256, SHA-384, SHA-512,
     SHA-512/224, and SHA-512/256 are RECOMMENDED for new applications.
     As of today, the best (known) collision attacks against these hash
     functions are generic attacks with complexity 2L/2, where L is the
     bit length of the hash output.  For the signature schemes in this
     document, a collision attack is easily translated into a signature
     forgery.  Therefore, the value L / 2 should be at least equal to the
     desired security level in bits of the signature scheme (a security
     level of B bits means that the best attack has complexity 2B).  The
     same rule of thumb can be applied to RSAES-OAEP; it is RECOMMENDED
     that the bit length of the seed (which is equal to the bit length of
     the hash output) be twice the desired security level in bits.

RFC 4055 3.1:
  3.1.  RSASSA-PSS Public Keys

     When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
     MUST employ the RSASSA-PSS-params syntax.  The parameters may be
     either absent or present when used as subject public key information.
     The parameters MUST be present when used in the algorithm identifier
     associated with a signature value.

     When signing, it is RECOMMENDED that the parameters, except for
     possibly saltLength, remain fixed for all usages of a given RSA key
     pair.

        id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }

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
           the default hash function is SHA-1.  Implementations MUST
           support SHA-1 and MAY support any of the other one-way hash
           functions listed in Section 2.1.  Implementations that perform
           signature generation MUST omit the hashAlgorithm field when
           SHA-1 is used, indicating that the default algorithm was used.
           Implementations that perform signature validation MUST
           recognize both the sha1Identifier algorithm identifier and an
           absent hashAlgorithm field as an indication that SHA-1 was
           used.

        maskGenAlgorithm

           The maskGenAlgorithm field identifies the mask generation
           function.  The default mask generation function is MGF1 with
           SHA-1.  For MGF1, it is strongly RECOMMENDED that the
           underlying hash function be the same as the one identified by
           hashAlgorithm.  Implementations MUST support MGF1.  MGF1
           requires a one-way hash function that is identified in the
           parameters field of the MGF1 algorithm identifier.
           Implementations MUST support SHA-1 and MAY support any of the

           other one-way hash functions listed in section Section 2.1.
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

        saltLength

           The saltLength field is the octet length of the salt.  For a
           given hashAlgorithm, the recommended value of saltLength is the
           number of octets in the hash value.  Unlike the other fields of
           type RSASSA-PSS-params, saltLength does not need to be fixed
           for a given RSA key pair; a different value could be used for
           each RSASSA-PSS signature generated.

        trailerField

           The trailerField field is an integer.  It provides
           compatibility with IEEE Std 1363a-2004 [P1363A].  The value
           MUST be 1, which represents the trailer field with hexadecimal
           value 0xBC.  Other trailer fields, including the trailer field
           composed of HashID concatenated with 0xCC that is specified in
           IEEE Std 1363a, are not supported.  Implementations that
           perform signature generation MUST omit the trailerField field,
           indicating that the default trailer field value was used.
           Implementations that perform signature validation MUST
           recognize both a present trailerField field with value 1 and an
           absent trailerField field.

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

        rSASSA-PSS-Default-Identifier  AlgorithmIdentifier  ::=  {
                             id-RSASSA-PSS, rSASSA-PSS-Default-Params }

        rSASSA-PSS-Default-Params RSASSA-PSS-Params ::= {
                             sha1Identifier, mgf1SHA1Identifier, 20, 1}
-/
/-- Two HashAlgorithm values name the same hash: equal, or the same listed
hash with absent or NULL parameters, which RFC 8017 B.1 makes equivalent:
"implementations MUST accept AlgorithmIdentifier values both without
parameters and with NULL parameters". RFC 4055 Section 3.1, MGF1: "an
(optional) parameter of NULL". -/
def HashSame (a b : AlgId) : Prop :=
  a = b ∨ ∃ d, digestOf a = some d ∧ digestOf b = some d ∧ HashParamsOk a ∧ HashParamsOk b

/- RFC text (verbatim):
RFC 8017 A.2.3:
  A.2.3.  RSASSA-PSS

     The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
     encryption scheme.

         id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

     RSASSA-PSS-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
         saltLength         [2] INTEGER            DEFAULT 20,
         trailerField       [3] TrailerField       DEFAULT trailerFieldBC
     }

     The fields of type RSASSA-PSS-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
        Appendix A.2.1).  The default hash function is SHA-1.

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
        (see Appendix A.2.1).  The default mask generation function is
        MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
        generation functions based on a hash function), it is RECOMMENDED
        that the underlying hash function be the same as the one
        identified by hashAlgorithm; see Note 2 in Section 9.1 for further
        comments.

     o  saltLength is the octet length of the salt.  It SHALL be an
        integer.  For a given hashAlgorithm, the default value of
        saltLength is the octet length of the hash value.  Unlike the
        other fields of type RSASSA-PSS-params, saltLength does not need
        to be fixed for a given RSA key pair.

     o  trailerField is the trailer field number, for compatibility with
        IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
        document, which represents the trailer field with hexadecimal
        value 0xbc.  Other trailer fields (including the trailer field
        HashID || 0xcc in IEEE 1363a) are not supported in this document.

         TrailerField ::= INTEGER { trailerFieldBC(1) }

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

         rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
             algorithm   id-RSASSA-PSS,
             parameters  RSASSA-PSS-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 saltLength          20,
                 trailerField        trailerFieldBC
             }
         }

         RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
             {PKCS1Algorithms}
         }

     Note: In some applications, the hash function underlying a signature
     scheme is identified separately from the rest of the operations in
     the signature scheme.  For instance, in PKCS #7 [RFC2315], a hash
     function identifier is placed before the message and a "digest
     encryption" algorithm identifier (indicating the rest of the
     operations) is carried with the signature.  In order for PKCS #7 to
     support the RSASSA-PSS signature scheme, an object identifier would
     need to be defined for the operations in RSASSA-PSS after the hash
     function (analogous to the RSAEncryption OID for the
     RSASSA-PKCS1-v1_5 scheme).  S/MIME Cryptographic Message Syntax (CMS)
     [RFC5652] takes a different approach.  Although a hash function
     identifier is placed before the message, an algorithm identifier for
     the full signature scheme may be carried with a CMS signature (this
     is done for DSA signatures).  Following this convention, the
     id-RSASSA-PSS OID can be used to identify RSASSA-PSS signatures in
     CMS.  Since CMS is considered the successor to PKCS #7 and new
     developments such as the addition of support for RSASSA-PSS will be
     pursued with respect to CMS rather than PKCS #7, an OID for the "rest
     of" RSASSA-PSS is not defined in this version of PKCS #1.

RFC 4055 2.2:
  2.2.  Mask Generation Functions

     One mask generation function is used with the RSASSA-PSS signature
     algorithm and the RSAES-OAEP key transport algorithm: MGF1 [P1v2.1].
     No other mask generation functions are supported by this
     specification.

     MGF1 is identified by the following object identifier:

        id-mgf1  OBJECT IDENTIFIER  ::=  { pkcs-1 8 }

     The parameters field associated with id-mgf1 MUST have a
     hashAlgorithm value which identifies the hash function being used
     with MGF1.  This value MUST be sha1Identifier, sha224Identifier,
     sha256Identifier, sha384Identifier, or sha512Identifier, as specified
     in Section 2.1.  Implementations MUST support the default value,
     sha1Identifier, and MAY support the other four values.

     The following algorithm identifiers have been assigned for each of
     these alternatives:

        mgf1SHA1Identifier  AlgorithmIdentifier  ::=
                             { id-mgf1, sha1Identifier }
        mgf1SHA224Identifier  AlgorithmIdentifier  ::=
                             { id-mgf1, sha224Identifier }
        mgf1SHA256Identifier  AlgorithmIdentifier  ::=
                             { id-mgf1, sha256Identifier }
        mgf1SHA384Identifier  AlgorithmIdentifier  ::=
                             { id-mgf1, sha384Identifier }
        mgf1SHA512Identifier  AlgorithmIdentifier  ::=
                             { id-mgf1, sha512Identifier }
-/
/-- Two MaskGenAlgorithm values name the same function: equal, or both
id-mgf1 over the same hash (`HashSame`). -/
def MgfSame (m n : AlgId) : Prop :=
  m = n ∨
  (m.algorithm = oidMgf1 ∧ n.algorithm = oidMgf1 ∧
    ∃ h h', Mgf1HashOf m h ∧ Mgf1HashOf n h' ∧ HashSame h h')

/- RFC text (verbatim):
RFC 4055 3.3:
  3.3.  RSASSA-PSS Signature Parameter Validation

     Three possible parameter validation scenarios exist for RSASSA-PSS
     signature values.

     1.  The key is identified by the rsaEncryption algorithm identifier.
         In this case no parameter validation is needed.

     2.  The key is identified by the id-RSASSA-PSS signature algorithm
         identifier, but the parameters field is absent.  In this case no
         parameter validation is needed.

     3.  The key is identified by the id-RSASSA-PSS signature algorithm
         identifier and the parameters are present.  In this case all
         parameters in the signature structure algorithm identifier MUST
         match the parameters in the key structure algorithm identifier
         except the saltLength field.  The saltLength field in the
         signature parameters MUST be greater or equal to that in the key
         parameters field.

RFC 4055 3.1:
  3.1.  RSASSA-PSS Public Keys

     When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
     MUST employ the RSASSA-PSS-params syntax.  The parameters may be
     either absent or present when used as subject public key information.
     The parameters MUST be present when used in the algorithm identifier
     associated with a signature value.

     When signing, it is RECOMMENDED that the parameters, except for
     possibly saltLength, remain fixed for all usages of a given RSA key
     pair.

        id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }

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
           the default hash function is SHA-1.  Implementations MUST
           support SHA-1 and MAY support any of the other one-way hash
           functions listed in Section 2.1.  Implementations that perform
           signature generation MUST omit the hashAlgorithm field when
           SHA-1 is used, indicating that the default algorithm was used.
           Implementations that perform signature validation MUST
           recognize both the sha1Identifier algorithm identifier and an
           absent hashAlgorithm field as an indication that SHA-1 was
           used.

        maskGenAlgorithm

           The maskGenAlgorithm field identifies the mask generation
           function.  The default mask generation function is MGF1 with
           SHA-1.  For MGF1, it is strongly RECOMMENDED that the
           underlying hash function be the same as the one identified by
           hashAlgorithm.  Implementations MUST support MGF1.  MGF1
           requires a one-way hash function that is identified in the
           parameters field of the MGF1 algorithm identifier.
           Implementations MUST support SHA-1 and MAY support any of the

           other one-way hash functions listed in section Section 2.1.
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

        saltLength

           The saltLength field is the octet length of the salt.  For a
           given hashAlgorithm, the recommended value of saltLength is the
           number of octets in the hash value.  Unlike the other fields of
           type RSASSA-PSS-params, saltLength does not need to be fixed
           for a given RSA key pair; a different value could be used for
           each RSASSA-PSS signature generated.

        trailerField

           The trailerField field is an integer.  It provides
           compatibility with IEEE Std 1363a-2004 [P1363A].  The value
           MUST be 1, which represents the trailer field with hexadecimal
           value 0xBC.  Other trailer fields, including the trailer field
           composed of HashID concatenated with 0xCC that is specified in
           IEEE Std 1363a, are not supported.  Implementations that
           perform signature generation MUST omit the trailerField field,
           indicating that the default trailer field value was used.
           Implementations that perform signature validation MUST
           recognize both a present trailerField field with value 1 and an
           absent trailerField field.

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

        rSASSA-PSS-Default-Identifier  AlgorithmIdentifier  ::=  {
                             id-RSASSA-PSS, rSASSA-PSS-Default-Params }

        rSASSA-PSS-Default-Params RSASSA-PSS-Params ::= {
                             sha1Identifier, mgf1SHA1Identifier, 20, 1}
-/
/-- RFC 4055 Section 3.3 scenario 3: with key parameters `k` present, "all
parameters in the signature structure algorithm identifier MUST match the
parameters in the key structure algorithm identifier except the saltLength
field. The saltLength field in the signature parameters MUST be greater or
equal to that in the key parameters field". Both sides have their defaults
applied (RFC 4055 Section 3.1: an absent field and its default value
explicitly present mean the same). -/
def PssParamsAllow (k sig : PssParams) : Prop :=
  HashSame k.hashAlgorithm sig.hashAlgorithm ∧
  MgfSame k.maskGenAlgorithm sig.maskGenAlgorithm ∧
  sig.trailerField = k.trailerField ∧
  k.saltLength ≤ sig.saltLength

/- RFC text (verbatim):
RFC 4055 1.2:
  1.2.  RSA Public Keys

     RFC 3280 [PROFILE] specifies the profile for using X.509 Certificates
     in Internet applications.  When an RSA public key is used for
     RSASSA-PSS digital signatures or RSAES-OAEP key transport, the
     conventions specified in this section augment RFC 3280.

     Traditionally, the rsaEncryption object identifier is used to
     identify RSA public keys.  However, to implement all of the
     recommendations described in Security Considerations (Section 8), the
     certificate user needs to be able to determine the form of digital
     signature or key transport that the RSA private key owner associates
     with the public key.

     The rsaEncryption object identifier continues to identify the subject
     public key when the RSA private key owner does not wish to limit the
     use of the public key exclusively to either RSASSA-PSS or RSAES-OAEP.
     In this case, the rsaEncryption object identifier MUST be used in the
     algorithm field within the subject public key information, and the
     parameters field MUST contain NULL.

        rsaEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 1 }

     Further discussion of the conventions associated with use of the
     rsaEncryption object identifier can be found in RFC 3279 (see
     [PKALGS], Section 2.3.1).

     When the RSA private key owner wishes to limit the use of the public
     key exclusively to RSASSA-PSS, then the id-RSASSA-PSS object
     identifier MUST be used in the algorithm field within the subject
     public key information, and, if present, the parameters field MUST
     contain RSASSA-PSS-params.  The id-RSASSA-PSS object identifier value
     and the RSASSA-PSS-params syntax are fully described in Section 3.

     When the RSA private key owner wishes to limit the use of the public
     key exclusively to RSAES-OAEP, then the id-RSAES-OAEP object
     identifier MUST be used in the algorithm field within the subject
     public key information, and, if present, the parameters field MUST
     contain RSAES-OAEP-params.  The id-RSAES-OAEP object identifier value
     and the RSAES-OAEP-params syntax are fully described in Section 4.

     Note: It is not possible to restrict the use of a key to a set of
     algorithms (i.e., RSASSA-PSS and RSAES-OAEP).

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

     The intended application for the key MAY be indicated in the keyUsage
     certificate extension (see [PROFILE], Section 4.2.1.3).

     If the keyUsage extension is present in an end-entity certificate
     that conveys an RSA public key with the id-RSASSA-PSS object
     identifier, then the keyUsage extension MUST contain one or both of
     the following values:

        nonRepudiation; and
        digitalSignature.

     If the keyUsage extension is present in a certification authority
     certificate that conveys an RSA public key with the id-RSASSA-PSS
     object identifier, then the keyUsage extension MUST contain one or
     more of the following values:

        nonRepudiation;
        digitalSignature;
        keyCertSign; and
        cRLSign.

     When a certificate conveys an RSA public key with the id-RSASSA-PSS
     object identifier, the certificate user MUST only use the certified
     RSA public key for RSASSA-PSS operations, and, if RSASSA-PSS-params
     is present, the certificate user MUST perform those operations using
     the one-way hash function, mask generation function, and trailer
     field identified in the subject public key algorithm identifier
     parameters within the certificate.

     If the keyUsage extension is present in a certificate conveys an RSA
     public key with the id-RSAES-OAEP object identifier, then the
     keyUsage extension MUST contain only the following values:

        keyEncipherment; and
        dataEncipherment.

     However, both keyEncipherment and dataEncipherment SHOULD NOT be
     present.

     When a certificate that conveys an RSA public key with the
     id-RSAES-OAEP object identifier, the certificate user MUST only use
     the certified RSA public key for RSAES-OAEP operations, and, if
     RSAES-OAEP-params is present, the certificate user MUST perform those
     operations using the one-way hash function and mask generation
     function identified in the subject public key algorithm identifier
     parameters within the certificate.

RFC 4055 3.1:
  3.1.  RSASSA-PSS Public Keys

     When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
     MUST employ the RSASSA-PSS-params syntax.  The parameters may be
     either absent or present when used as subject public key information.
     The parameters MUST be present when used in the algorithm identifier
     associated with a signature value.

     When signing, it is RECOMMENDED that the parameters, except for
     possibly saltLength, remain fixed for all usages of a given RSA key
     pair.

        id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }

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
           the default hash function is SHA-1.  Implementations MUST
           support SHA-1 and MAY support any of the other one-way hash
           functions listed in Section 2.1.  Implementations that perform
           signature generation MUST omit the hashAlgorithm field when
           SHA-1 is used, indicating that the default algorithm was used.
           Implementations that perform signature validation MUST
           recognize both the sha1Identifier algorithm identifier and an
           absent hashAlgorithm field as an indication that SHA-1 was
           used.

        maskGenAlgorithm

           The maskGenAlgorithm field identifies the mask generation
           function.  The default mask generation function is MGF1 with
           SHA-1.  For MGF1, it is strongly RECOMMENDED that the
           underlying hash function be the same as the one identified by
           hashAlgorithm.  Implementations MUST support MGF1.  MGF1
           requires a one-way hash function that is identified in the
           parameters field of the MGF1 algorithm identifier.
           Implementations MUST support SHA-1 and MAY support any of the

           other one-way hash functions listed in section Section 2.1.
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

        saltLength

           The saltLength field is the octet length of the salt.  For a
           given hashAlgorithm, the recommended value of saltLength is the
           number of octets in the hash value.  Unlike the other fields of
           type RSASSA-PSS-params, saltLength does not need to be fixed
           for a given RSA key pair; a different value could be used for
           each RSASSA-PSS signature generated.

        trailerField

           The trailerField field is an integer.  It provides
           compatibility with IEEE Std 1363a-2004 [P1363A].  The value
           MUST be 1, which represents the trailer field with hexadecimal
           value 0xBC.  Other trailer fields, including the trailer field
           composed of HashID concatenated with 0xCC that is specified in
           IEEE Std 1363a, are not supported.  Implementations that
           perform signature generation MUST omit the trailerField field,
           indicating that the default trailer field value was used.
           Implementations that perform signature validation MUST
           recognize both a present trailerField field with value 1 and an
           absent trailerField field.

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

        rSASSA-PSS-Default-Identifier  AlgorithmIdentifier  ::=  {
                             id-RSASSA-PSS, rSASSA-PSS-Default-Params }

        rSASSA-PSS-Default-Params RSASSA-PSS-Params ::= {
                             sha1Identifier, mgf1SHA1Identifier, 20, 1}
-/
/-- A use of an RSA key: an RSASSA-PSS signature with the given parameters
(defaults applied), or any other RSA scheme (RSAES-OAEP, RSAES-PKCS1-v1_5,
RSASSA-PKCS1-v1_5). -/
inductive RsaUse
  | pssSignature (sig : PssParams)
  | otherScheme

/- RFC text (verbatim):
RFC 4055 1.2:
  1.2.  RSA Public Keys

     RFC 3280 [PROFILE] specifies the profile for using X.509 Certificates
     in Internet applications.  When an RSA public key is used for
     RSASSA-PSS digital signatures or RSAES-OAEP key transport, the
     conventions specified in this section augment RFC 3280.

     Traditionally, the rsaEncryption object identifier is used to
     identify RSA public keys.  However, to implement all of the
     recommendations described in Security Considerations (Section 8), the
     certificate user needs to be able to determine the form of digital
     signature or key transport that the RSA private key owner associates
     with the public key.

     The rsaEncryption object identifier continues to identify the subject
     public key when the RSA private key owner does not wish to limit the
     use of the public key exclusively to either RSASSA-PSS or RSAES-OAEP.
     In this case, the rsaEncryption object identifier MUST be used in the
     algorithm field within the subject public key information, and the
     parameters field MUST contain NULL.

        rsaEncryption  OBJECT IDENTIFIER  ::=  { pkcs-1 1 }

     Further discussion of the conventions associated with use of the
     rsaEncryption object identifier can be found in RFC 3279 (see
     [PKALGS], Section 2.3.1).

     When the RSA private key owner wishes to limit the use of the public
     key exclusively to RSASSA-PSS, then the id-RSASSA-PSS object
     identifier MUST be used in the algorithm field within the subject
     public key information, and, if present, the parameters field MUST
     contain RSASSA-PSS-params.  The id-RSASSA-PSS object identifier value
     and the RSASSA-PSS-params syntax are fully described in Section 3.

     When the RSA private key owner wishes to limit the use of the public
     key exclusively to RSAES-OAEP, then the id-RSAES-OAEP object
     identifier MUST be used in the algorithm field within the subject
     public key information, and, if present, the parameters field MUST
     contain RSAES-OAEP-params.  The id-RSAES-OAEP object identifier value
     and the RSAES-OAEP-params syntax are fully described in Section 4.

     Note: It is not possible to restrict the use of a key to a set of
     algorithms (i.e., RSASSA-PSS and RSAES-OAEP).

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

     The intended application for the key MAY be indicated in the keyUsage
     certificate extension (see [PROFILE], Section 4.2.1.3).

     If the keyUsage extension is present in an end-entity certificate
     that conveys an RSA public key with the id-RSASSA-PSS object
     identifier, then the keyUsage extension MUST contain one or both of
     the following values:

        nonRepudiation; and
        digitalSignature.

     If the keyUsage extension is present in a certification authority
     certificate that conveys an RSA public key with the id-RSASSA-PSS
     object identifier, then the keyUsage extension MUST contain one or
     more of the following values:

        nonRepudiation;
        digitalSignature;
        keyCertSign; and
        cRLSign.

     When a certificate conveys an RSA public key with the id-RSASSA-PSS
     object identifier, the certificate user MUST only use the certified
     RSA public key for RSASSA-PSS operations, and, if RSASSA-PSS-params
     is present, the certificate user MUST perform those operations using
     the one-way hash function, mask generation function, and trailer
     field identified in the subject public key algorithm identifier
     parameters within the certificate.

     If the keyUsage extension is present in a certificate conveys an RSA
     public key with the id-RSAES-OAEP object identifier, then the
     keyUsage extension MUST contain only the following values:

        keyEncipherment; and
        dataEncipherment.

     However, both keyEncipherment and dataEncipherment SHOULD NOT be
     present.

     When a certificate that conveys an RSA public key with the
     id-RSAES-OAEP object identifier, the certificate user MUST only use
     the certified RSA public key for RSAES-OAEP operations, and, if
     RSAES-OAEP-params is present, the certificate user MUST perform those
     operations using the one-way hash function and mask generation
     function identified in the subject public key algorithm identifier
     parameters within the certificate.

RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 4055 3.3:
  3.3.  RSASSA-PSS Signature Parameter Validation

     Three possible parameter validation scenarios exist for RSASSA-PSS
     signature values.

     1.  The key is identified by the rsaEncryption algorithm identifier.
         In this case no parameter validation is needed.

     2.  The key is identified by the id-RSASSA-PSS signature algorithm
         identifier, but the parameters field is absent.  In this case no
         parameter validation is needed.

     3.  The key is identified by the id-RSASSA-PSS signature algorithm
         identifier and the parameters are present.  In this case all
         parameters in the signature structure algorithm identifier MUST
         match the parameters in the key structure algorithm identifier
         except the saltLength field.  The saltLength field in the
         signature parameters MUST be greater or equal to that in the key
         parameters field.
-/
/-- What a key's algorithm identifier allows it to be used for.
RFC 4055 Section 1.2: rsaEncryption is used "when the RSA private key owner
does not wish to limit the use of the public key", and id-RSASSA-PSS when the
owner "wishes to limit the use of the public key exclusively to RSASSA-PSS".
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

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
/-- A OneAsymmetricKey: its fields and the key they carry. -/
structure OneAsymmetricKey where
  raw : RawOak
  material : KeyMaterial

/- States no RFC rule: two attribute lists that are the same SET OF value; states no rule of its own. -/
/-- A SET OF denotes an unordered collection: two readings with the same
components in another order mean the same thing (X.680 SET OF). -/
def AttrsEquiv : Option (List Attribute) → Option (List Attribute) → Prop
  | none, none => True
  | some xs, some ys =>
      ∃ zs, zs.Perm ys ∧
        List.Forall₂ (fun a b => a.attrType = b.attrType ∧ a.values.Perm b.values) xs zs
  | _, _ => False

/- States no RFC rule: two OneAsymmetricKey values that are the same abstract value (attribute SET OF order is not significant, X.680); states no rule of its own. -/
def OneAsymmetricKey.Equiv (a b : OneAsymmetricKey) : Prop :=
  a.raw.version = b.raw.version ∧
  a.raw.privateKeyAlgorithm = b.raw.privateKeyAlgorithm ∧
  a.raw.privateKey = b.raw.privateKey ∧
  AttrsEquiv a.raw.attributes b.raw.attributes ∧
  a.raw.publicKey = b.raw.publicKey ∧
  a.raw.extensions = b.raw.extensions ∧
  a.material = b.material

/- RFC text (verbatim):
RFC 8410 7:
  7.  Private Key Format

     "Asymmetric Key Packages" [RFC5958] describes how to encode a private
     key in a structure that both identifies what algorithm the private
     key is for and allows for the public key and additional attributes
     about the key to be included as well.  For illustration, the ASN.1
     structure OneAsymmetricKey is replicated below.  The algorithm-
     specific details of how a private key is encoded are left for the
     document describing the algorithm itself.

     OneAsymmetricKey ::= SEQUENCE {
        version Version,
        privateKeyAlgorithm PrivateKeyAlgorithmIdentifier,
        privateKey PrivateKey,
        attributes [0] IMPLICIT Attributes OPTIONAL,
        ...,
        [[2: publicKey [1] IMPLICIT PublicKey OPTIONAL ]],
        ...
     }

     PrivateKey ::= OCTET STRING

     PublicKey ::= BIT STRING

     For the keys defined in this document, the private key is always an
     opaque byte sequence.  The ASN.1 type CurvePrivateKey is defined in
     this document to hold the byte sequence.  Thus, when encoding a
     OneAsymmetricKey object, the private key is wrapped in a
     CurvePrivateKey object and wrapped by the OCTET STRING of the
     "privateKey" field.

     CurvePrivateKey ::= OCTET STRING

     To encode an EdDSA, X25519, or X448 private key, the "privateKey"
     field will hold the encoded private key.  The "privateKeyAlgorithm"
     field uses the AlgorithmIdentifier structure.  The structure is
     encoded as defined above.  If present, the "publicKey" field will
     hold the encoded key as defined in [RFC7748] and [RFC8032].

     The following is an example of a private key encoded using the
     textual encoding defined in [RFC7468].

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The following example, in addition to encoding the private key, has
     an attribute included as well as the public key.  As with the prior
     example, the textual encoding defined in [RFC7468] is used.

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY------

     NOTE: There exist some private key import functions that have not
     picked up the new ASN.1 structure OneAsymmetricKey that is defined in
     [RFC7748].  This means that they will not accept a private key
     structure that contains the public key field.  This means a balancing
     act needs to be done between being able to do a consistency check on
     the key pair and widest ability to import the key.
-/
/-- RFC 7748 Sections 5 and 6, through RFC 8410 Section 7: generated
X25519 and X448 public keys use the canonical output of encodeUCoordinate.
Receivers also accept equivalent noncanonical u encodings, so this cannot
be represented as a decoder rejection or a mathematical pair mismatch. -/
def OakGeneratorRules (k : RawOak) : Prop :=
  ∀ bits t priv, k.publicKey = some bits → NodeEncodes .ber t k.privateKey →
    OctetStr .ber .universal 4 t priv →
    (classify k.privateKeyAlgorithm.algorithm = .curve .x25519 → bitsToBytes bits = x25519Public priv) ∧
    (classify k.privateKeyAlgorithm.algorithm = .curve .x448 → bitsToBytes bits = x448Public priv)

/-! ## 9. Formats and conformance -/

/- States no RFC rule: the shape of a format statement; the rules are quoted on each format. -/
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

/- States no RFC rule: input that breaks no MUST rule of a format. -/
/-- Breaks no MUST rule: a decoder may accept it with this value. -/
def Format.Acceptable {V : Type} (F : Format V) (r : Rules) (b : Bytes) (v : V) : Prop :=
  F.denotes r b v ∧ ∀ e, ¬ F.must r b e

/- States no RFC rule: input that passes every check of a format. -/
/-- Passes every check: a decoder must accept it with this value. -/
def Format.Valid {V : Type} (F : Format V) (r : Rules) (b : Bytes) (v : V) : Prop :=
  F.Acceptable r b v ∧ ∀ e, ¬ F.may r b e

/- States no RFC rule: what a conforming decoder for a format does; the rules are quoted on each format. -/
/-- A conforming decoder for rules `r`. It accepts only acceptable input with
its meaning, rejects only with a permitted code, and accepts all valid input.
Input breaking a MUST rule has no acceptable reading, so it is rejected. -/
structure Format.Decoder {V : Type} (F : Format V) (r : Rules) (dec : Bytes → Except Error V) :
    Prop where
  ok_sound : ∀ b v, dec b = .ok v → ∃ v', F.Acceptable r b v' ∧ F.equiv v v'
  error_sound : ∀ b e, dec b = .error e → F.must r b e ∨ F.may r b e
  complete : ∀ b v, F.Valid r b v → ∃ v', dec b = .ok v' ∧ F.equiv v' v

/- RFC text (verbatim):
RFC 5480 2.1.1:
  2.1.1.  Unrestricted Algorithm Identifier and Parameters

     The "unrestricted" algorithm identifier is:

       id-ecPublicKey OBJECT IDENTIFIER ::= {
         iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

     The public key (ECPoint) syntax is described in Section 2.2.

     The parameter for id-ecPublicKey is as follows and MUST always be
     present:

       ECParameters ::= CHOICE {
         namedCurve         OBJECT IDENTIFIER
         -- implicitCurve   NULL
         -- specifiedCurve  SpecifiedECDomain
       }
         -- implicitCurve and specifiedCurve MUST NOT be used in PKIX.
         -- Details for SpecifiedECDomain can be found in [X9.62].
         -- Any future additions to this CHOICE should be coordinated
         -- with ANSI X9.

     The fields in ECParameters have the following meanings:

        o namedCurve identifies all the required values for a particular
          set of elliptic curve domain parameters to be represented by an
          object identifier.  This choice MUST be supported.  See Section
          2.1.1.1.

        o implicitCurve allows the elliptic curve domain parameters to be
          inherited.  This choice MUST NOT be used.

        o specifiedCurve, which is of type SpecifiedECDomain type (defined
          in [X9.62]), allows all of the elliptic curve domain parameters
          to be explicitly specified.  This choice MUST NOT be used.  See
          Section 5, "ASN.1 Considerations".

     The addition of any new choices in ECParameters needs to be
     coordinated with ANSI X9.

     The AlgorithmIdentifier within SubjectPublicKeyInfo is the only place
     within a certificate where the elliptic curve domain parameters may
     be located.  If the elliptic curve domain parameters are not present,
     then clients MUST reject the certificate.

RFC 5480 2.2:
  2.2.  Subject Public Key

     The subjectPublicKey from SubjectPublicKeyInfo is the ECC public key.
     ECC public keys have the following syntax:

       ECPoint ::= OCTET STRING

     Implementations of Elliptic Curve Cryptography according to this
     document MUST support the uncompressed form and MAY support the
     compressed form of the ECC public key.  The hybrid form of the ECC
     public key from [X9.62] MUST NOT be used.  As specified in [SEC1]:

        o The elliptic curve public key (a value of type ECPoint that is
          an OCTET STRING) is mapped to a subjectPublicKey (a value of
          type BIT STRING) as follows: the most significant bit of the
          OCTET STRING value becomes the most significant bit of the BIT
          STRING value, and so on; the least significant bit of the OCTET
          STRING becomes the least significant bit of the BIT STRING.
          Conversion routines are found in Sections 2.3.1 and 2.3.2 of
          [SEC1].

        o The first octet of the OCTET STRING indicates whether the key is
          compressed or uncompressed.  The uncompressed form is indicated
          by 0x04 and the compressed form is indicated by either 0x02 or
          0x03 (see 2.3.3 in [SEC1]).  The public key MUST be rejected if
          any other value is included in the first octet.

RFC 5915 4:
  4.  Other Considerations

     When generating a transfer encoding, generators SHOULD use
     Distinguished Encoding Rules (DER) [X.690] and receivers SHOULD be
     prepared to handle Basic Encoding Rules (BER) [X.690] and DER
     [X.690].

     Section 1 described a format for transporting EC private keys (i.e.,
     converting ECPrivateKey to PrivateKeyInfo [PKCS#8]); however, this
     format can also be used for local storage.

     Local storage of an unencrypted ECPrivateKey object is out of scope
     of this document.  However, one popular format uses the .pem file
     extension.  It is the PEM encoding, which is the Base64 encoding (see
     Section 4 of [RFC4648]), of the DER-encoded ECPrivateKey object that
     is sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----

     Another local storage format uses the .der file extension.  In this
     case, it is a DER [X.690] encoding of the ECPrivateKey object.

     Local storage of an encrypted ECPrivateKey object is out of scope of
     this document.  However, ECPrivateKey should be the format for the
     plaintext key being encrypted.  DER [X.690] encoding the ECPrivateKey
     will promote interoperability if the key is encrypted for transport
     to another party.  PEM encoding the DER-encoded ECPrivateKey is
     common; "Proc-Type:" and "DEK-INFO:" fields [RFC1421] followed by the
     DER-encoded ECPrivateKey are sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----

RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.

RFC 8017 A.1.2:
  A.1.2.  RSA Private Key Syntax

     An RSA private key should be represented with the ASN.1 type
     RSAPrivateKey:

           RSAPrivateKey ::= SEQUENCE {
               version           Version,
               modulus           INTEGER,  -- n
               publicExponent    INTEGER,  -- e
               privateExponent   INTEGER,  -- d
               prime1            INTEGER,  -- p
               prime2            INTEGER,  -- q
               exponent1         INTEGER,  -- d mod (p-1)
               exponent2         INTEGER,  -- d mod (q-1)
               coefficient       INTEGER,  -- (inverse of q) mod p
               otherPrimeInfos   OtherPrimeInfos OPTIONAL
           }

     The fields of type RSAPrivateKey have the following meanings:

     o  version is the version number, for compatibility with future
        revisions of this document.  It SHALL be 0 for this version of the
        document, unless multi-prime is used; in which case, it SHALL be
        1.

              Version ::= INTEGER { two-prime(0), multi(1) }
                 (CONSTRAINED BY
                 {-- version must be multi if otherPrimeInfos present --})

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.

     o  privateExponent is the RSA private exponent d.

     o  prime1 is the prime factor p of n.

     o  prime2 is the prime factor q of n.

     o  exponent1 is d mod (p - 1).

     o  exponent2 is d mod (q - 1).

     o  coefficient is the CRT coefficient q^(-1) mod p.

     o  otherPrimeInfos contains the information for the additional primes
        r_3, ..., r_u, in order.  It SHALL be omitted if version is 0 and
        SHALL contain at least one instance of OtherPrimeInfo if version
        is 1.

              OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo

              OtherPrimeInfo ::= SEQUENCE {
                  prime             INTEGER,  -- ri
                  exponent          INTEGER,  -- di
                  coefficient       INTEGER   -- ti
              }

     The fields of type OtherPrimeInfo have the following meanings:

     o  prime is a prime factor r_i of n, where i >= 3.

     o  exponent is d_i = d mod (r_i - 1).

     o  coefficient is the CRT coefficient t_i = (r_1 * r_2 * ... *
        r_(i-1))^(-1) mod r_i.

     Note: It is important to protect the RSA private key against both
     disclosure and modification.  Techniques for such protection are
     outside the scope of this document.  Methods for storing and
     distributing private keys and other cryptographic data are described
     in PKCS #12 and #15.

RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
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

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/
/-- A generator writing value `v` as `b` under rules `r` conforms: `b`
denotes `v`, breaks no MUST rule, fails no check except those listed in
`generatorMayTrigger`, and meets the generator-only encoding rules
(including RFC 7748 Section 5 canonical output). -/
def Format.Generated {V : Type} (F : Format V) (r : Rules) (v : V) (b : Bytes) : Prop :=
  F.denotes r b v ∧ (∀ e, ¬ F.must r b e) ∧ (∀ e, F.may r b e → generatorMayTrigger e) ∧
    F.generatorRules r b v

/-! ### The formats -/

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 5208 5:
  5.  Private-Key Information Syntax

     This section gives the syntax for private-key information.

     Private-key information shall have ASN.1 type PrivateKeyInfo:

        PrivateKeyInfo ::= SEQUENCE {
          version                   Version,
          privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
          privateKey                PrivateKey,
          attributes           [0]  IMPLICIT Attributes OPTIONAL }

        Version ::= INTEGER

        PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier

        PrivateKey ::= OCTET STRING

        Attributes ::= SET OF Attribute

     The fields of type PrivateKeyInfo have the following meanings:

        version is the syntax version number, for compatibility with
        future revisions of this document.  It shall be 0 for this version
        of the document.

        privateKeyAlgorithm identifies the private-key algorithm.  One
        example of a private-key algorithm is PKCS #1's rsaEncryption
        [PKCS#1].

        privateKey is an octet string whose contents are the value of the
        private key.  The interpretation of the contents is defined in the
        registration of the private-key algorithm.  For an RSA private
        key, for example, the contents are a BER encoding of a value of
        type RSAPrivateKey.

        attributes is a set of attributes.  These are the extended
        information that is encrypted along with the private-key
        information.
-/
/-- OneAsymmetricKey / PrivateKeyInfo (RFC 5958 Section 2, RFC 5208
Section 5). -/
def oneAsymmetricKey (km : KeyMath) (reg : Charsets.Iso2022.Register) :
    Format OneAsymmetricKey where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ OakTlv r reg t v.raw ∧ MaterialOf r v.raw v.material
  must r b e := LayerMust r (OakTlv r reg) (OakMust r) b e
  may r b e := LayerMay r (OakTlv r reg) (OakMay km r) b e
  equiv := OneAsymmetricKey.Equiv
  generatorRules _ _ v := OakGeneratorRules v.raw

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
/-- AsymmetricKeyPackage (RFC 5958 Section 2). -/
def asymmetricKeyPackage (km : KeyMath) (reg : Charsets.Iso2022.Register) :
    Format (List OneAsymmetricKey) where
  denotes r b vs := ∃ t ts, NodeEncodes r t b ∧ t = .cons ⟨.universal, 16⟩ ts ∧
    List.Forall₂ (fun x v => OakTlv r reg x v.raw ∧ MaterialOf r v.raw v.material) ts vs
  must r b e := LayerMust r (PackageTlv r reg)
    (fun ks e => (e = .emptyPackage ∧ ks = []) ∨ ∃ k ∈ ks, OakMust r k e) b e
  may r b e := LayerMay r (PackageTlv r reg) (fun ks e => ∃ k ∈ ks, OakMay km r k e) b e
  equiv := List.Forall₂ OneAsymmetricKey.Equiv
  generatorRules _ _ vs := ∀ v ∈ vs, OakGeneratorRules v.raw

/- RFC text (verbatim):
RFC 5958 3:
  3.  Encrypted Private Key Info

     This section gives the syntax for encrypted private-key information,
     which is used by [P12].

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

       EncryptedPrivateKeyInfo ::= SEQUENCE {
         encryptionAlgorithm  EncryptionAlgorithmIdentifier,
         encryptedData        EncryptedData }

       EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { CONTENT-ENCRYPTION,
                                            { KeyEncryptionAlgorithms } }

       EncryptedData ::= OCTET STRING

     The fields in EncryptedPrivateKeyInfo are used as follows:

     - encryptionAlgorithm identifies the algorithm under which the
       private-key information is encrypted.

     - encryptedData is the result of encrypting the private-key
       information  (i.e., the PrivateKeyInfo).

     The encryption process involves the following two steps:

     1. The private-key information is encoded, yielding an octet string.
        Generators SHOULD use DER [X.690] and receivers MUST support BER
        [X.690], which also includes DER [X.690].

     2. The result of step 1 is encrypted with the secret key to give an
        octet string, the result of the encryption process.

RFC 5208 6:
  6.  Encrypted Private-Key Information Syntax

     This section gives the syntax for encrypted private-key information.

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

        EncryptedPrivateKeyInfo ::= SEQUENCE {
          encryptionAlgorithm  EncryptionAlgorithmIdentifier,
          encryptedData        EncryptedData }

        EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier

        EncryptedData ::= OCTET STRING

     The fields of type EncryptedPrivateKeyInfo have the following
     meanings:

        encryptionAlgorithm identifies the algorithm under which the
        private-key information is encrypted.  Two examples are PKCS #5's
        pbeWithMD2AndDES-CBC and pbeWithMD5AndDES-CBC [PKCS#5].

        encryptedData is the result of encrypting the private-key
        information.

     The encryption process involves the following two steps:

        1. The private-key information is BER encoded, yielding an octet
           string.

        2. The result of step 1 is encrypted with the secret key to give
           an octet string, the result of the encryption process.
-/
/-- EncryptedPrivateKeyInfo (RFC 5958 Section 3, RFC 5208 Section 6). The
encryption algorithm set is open (KeyEncryptionAlgorithms, "Extensible");
these RFCs put no rule on the outer value beyond its syntax. -/
def encryptedPrivateKeyInfo (reg : Charsets.Iso2022.Register) :
    Format EncryptedPrivateKeyInfo where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ EpkiTlv r reg t v
  must r b e := LayerMust r (EpkiTlv r reg) (fun _ _ => False) b e
  may _ _ _ := False
  equiv := (· = ·)

/- States no RFC rule: a key-encryption algorithm's decryption, a parameter; the algorithms are outside these RFCs. -/
/-- A key-encryption algorithm's decryption (RFC 8018 and others; outside
these RFCs). -/
structure Decryption where
  decrypt : AlgId → Bytes → Option Bytes

/- RFC text (verbatim):
RFC 5958 3:
  3.  Encrypted Private Key Info

     This section gives the syntax for encrypted private-key information,
     which is used by [P12].

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

       EncryptedPrivateKeyInfo ::= SEQUENCE {
         encryptionAlgorithm  EncryptionAlgorithmIdentifier,
         encryptedData        EncryptedData }

       EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { CONTENT-ENCRYPTION,
                                            { KeyEncryptionAlgorithms } }

       EncryptedData ::= OCTET STRING

     The fields in EncryptedPrivateKeyInfo are used as follows:

     - encryptionAlgorithm identifies the algorithm under which the
       private-key information is encrypted.

     - encryptedData is the result of encrypting the private-key
       information  (i.e., the PrivateKeyInfo).

     The encryption process involves the following two steps:

     1. The private-key information is encoded, yielding an octet string.
        Generators SHOULD use DER [X.690] and receivers MUST support BER
        [X.690], which also includes DER [X.690].

     2. The result of step 1 is encrypted with the secret key to give an
        octet string, the result of the encryption process.
-/
/-- RFC 5958 Section 3: encryptedData is the encryption of the encoded
PrivateKeyInfo; "receivers MUST support BER", so the plaintext is read as BER
(which includes DER). -/
def EncryptedHolds (km : KeyMath) (reg : Charsets.Iso2022.Register) (dec : Decryption)
    (v : EncryptedPrivateKeyInfo) (k : OneAsymmetricKey) : Prop :=
  ∃ pt, dec.decrypt v.encryptionAlgorithm v.encryptedData = some pt ∧
    (oneAsymmetricKey km reg).Acceptable .ber pt k

/- RFC text (verbatim):
RFC 5958 3:
  3.  Encrypted Private Key Info

     This section gives the syntax for encrypted private-key information,
     which is used by [P12].

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

       EncryptedPrivateKeyInfo ::= SEQUENCE {
         encryptionAlgorithm  EncryptionAlgorithmIdentifier,
         encryptedData        EncryptedData }

       EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { CONTENT-ENCRYPTION,
                                            { KeyEncryptionAlgorithms } }

       EncryptedData ::= OCTET STRING

     The fields in EncryptedPrivateKeyInfo are used as follows:

     - encryptionAlgorithm identifies the algorithm under which the
       private-key information is encrypted.

     - encryptedData is the result of encrypting the private-key
       information  (i.e., the PrivateKeyInfo).

     The encryption process involves the following two steps:

     1. The private-key information is encoded, yielding an octet string.
        Generators SHOULD use DER [X.690] and receivers MUST support BER
        [X.690], which also includes DER [X.690].

     2. The result of step 1 is encrypted with the secret key to give an
        octet string, the result of the encryption process.
-/
/-- RFC 5958 Section 3, steps 1 and 2: a generator encrypts a conforming
PrivateKeyInfo encoding. Syntactic plaintext acceptance alone would allow
invalid key values that a permissive decoder is allowed to return. The
decryption operation belongs to the selected encryption algorithm. -/
def EncryptedGenerated (km : KeyMath) (reg : Charsets.Iso2022.Register) (dec : Decryption)
    (v : EncryptedPrivateKeyInfo) (k : OneAsymmetricKey) (r : Rules) (b : Bytes) : Prop :=
  (encryptedPrivateKeyInfo reg).Generated r v b ∧
  ∃ pt, dec.decrypt v.encryptionAlgorithm v.encryptedData = some pt ∧
    (oneAsymmetricKey km reg).Generated .ber k pt

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
/-- ECPrivateKey on its own (RFC 5915 Sections 3 and 4) with its curve:
`none` when the key names a curve outside the scope (accepted without
interpreting the key, see the header). -/
structure EcKeyValue where
  key : EcPrivateKey
  curve : Option Curve

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.
-/
def ecPrivateKey (km : KeyMath) : Format EcKeyValue where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ EcPrivateKeyTlv r t v.key ∧
    ecKeyCurve .standalone v.key = v.curve
  must r b e := LayerMust r (EcPrivateKeyTlv r) (EcKeyMust .standalone) b e
  may r b e := LayerMay r (EcPrivateKeyTlv r) (EcKeyMay km .standalone) b e
  equiv a b := a.key = b.key ∧ a.curve = b.curve

/- RFC text (verbatim):
RFC 8017 A.1.2:
  A.1.2.  RSA Private Key Syntax

     An RSA private key should be represented with the ASN.1 type
     RSAPrivateKey:

           RSAPrivateKey ::= SEQUENCE {
               version           Version,
               modulus           INTEGER,  -- n
               publicExponent    INTEGER,  -- e
               privateExponent   INTEGER,  -- d
               prime1            INTEGER,  -- p
               prime2            INTEGER,  -- q
               exponent1         INTEGER,  -- d mod (p-1)
               exponent2         INTEGER,  -- d mod (q-1)
               coefficient       INTEGER,  -- (inverse of q) mod p
               otherPrimeInfos   OtherPrimeInfos OPTIONAL
           }

     The fields of type RSAPrivateKey have the following meanings:

     o  version is the version number, for compatibility with future
        revisions of this document.  It SHALL be 0 for this version of the
        document, unless multi-prime is used; in which case, it SHALL be
        1.

              Version ::= INTEGER { two-prime(0), multi(1) }
                 (CONSTRAINED BY
                 {-- version must be multi if otherPrimeInfos present --})

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.

     o  privateExponent is the RSA private exponent d.

     o  prime1 is the prime factor p of n.

     o  prime2 is the prime factor q of n.

     o  exponent1 is d mod (p - 1).

     o  exponent2 is d mod (q - 1).

     o  coefficient is the CRT coefficient q^(-1) mod p.

     o  otherPrimeInfos contains the information for the additional primes
        r_3, ..., r_u, in order.  It SHALL be omitted if version is 0 and
        SHALL contain at least one instance of OtherPrimeInfo if version
        is 1.

              OtherPrimeInfos ::= SEQUENCE SIZE(1..MAX) OF OtherPrimeInfo

              OtherPrimeInfo ::= SEQUENCE {
                  prime             INTEGER,  -- ri
                  exponent          INTEGER,  -- di
                  coefficient       INTEGER   -- ti
              }

     The fields of type OtherPrimeInfo have the following meanings:

     o  prime is a prime factor r_i of n, where i >= 3.

     o  exponent is d_i = d mod (r_i - 1).

     o  coefficient is the CRT coefficient t_i = (r_1 * r_2 * ... *
        r_(i-1))^(-1) mod r_i.

     Note: It is important to protect the RSA private key against both
     disclosure and modification.  Techniques for such protection are
     outside the scope of this document.  Methods for storing and
     distributing private keys and other cryptographic data are described
     in PKCS #12 and #15.
-/
/-- RSAPrivateKey on its own (RFC 8017 A.1.2). -/
def rsaPrivateKey : Format RsaPrivateKey where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ RsaPrivateKeyTlv t v
  must r b e := LayerMust r RsaPrivateKeyTlv RsaKeyMust b e
  may r b e := LayerMay r RsaPrivateKeyTlv RsaKeyMay b e
  equiv := (· = ·)

/- RFC text (verbatim):
RFC 8017 A.1.1:
  A.1.1.  RSA Public Key Syntax

     An RSA public key should be represented with the ASN.1 type
     RSAPublicKey:

           RSAPublicKey ::= SEQUENCE {
               modulus           INTEGER,  -- n
               publicExponent    INTEGER   -- e
           }

     The fields of type RSAPublicKey have the following meanings:

     o  modulus is the RSA modulus n.

     o  publicExponent is the RSA public exponent e.
-/
/-- RSAPublicKey on its own (RFC 8017 A.1.1); a decoder may check it against
Section 3.1. -/
def rsaPublicKey : Format RsaPublicKey where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ RsaPublicKeyTlv t v
  must r b e := LayerMust r RsaPublicKeyTlv (fun _ _ => False) b e
  may r b e := LayerMay r RsaPublicKeyTlv (fun k e => e = .invalidKey ∧ ¬ k.MathValid) b e
  equiv := (· = ·)

/-! ### Generator rules beyond validity -/

/- RFC text (verbatim):
RFC 5958 7.1:
  7.1.  Registration of media subtype application/pkcs8

     Type name: application

     Subtype name: pkcs8

     Required parameters: None

     Optional parameters: None

     Encoding considerations: binary

     Security considerations: Carries a cryptographic private key.
                              See section 6.

     Interoperability considerations:

           The PKCS #8 object inside this media type MUST be DER-encoded
           PrivateKeyInfo.

     Published specification: RFC 5958

     Applications which use this media type:

       Any MIME-compliant transport that processes asymmetric keys.

     Additional information:

       Magic number(s): None
       File extension(s): .p8
       Macintosh File Type Code(s):

     Person & email address to contact for further information:

       Sean Turner <turners@ieca.com>

     Restrictions on usage: none

     Author:

       Sean Turner <turners@ieca.com>

     Intended usage: COMMON

     Change controller:

       The IESG

RFC 5208 5:
  5.  Private-Key Information Syntax

     This section gives the syntax for private-key information.

     Private-key information shall have ASN.1 type PrivateKeyInfo:

        PrivateKeyInfo ::= SEQUENCE {
          version                   Version,
          privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
          privateKey                PrivateKey,
          attributes           [0]  IMPLICIT Attributes OPTIONAL }

        Version ::= INTEGER

        PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier

        PrivateKey ::= OCTET STRING

        Attributes ::= SET OF Attribute

     The fields of type PrivateKeyInfo have the following meanings:

        version is the syntax version number, for compatibility with
        future revisions of this document.  It shall be 0 for this version
        of the document.

        privateKeyAlgorithm identifies the private-key algorithm.  One
        example of a private-key algorithm is PKCS #1's rsaEncryption
        [PKCS#1].

        privateKey is an octet string whose contents are the value of the
        private key.  The interpretation of the contents is defined in the
        registration of the private-key algorithm.  For an RSA private
        key, for example, the contents are a BER encoding of a value of
        type RSAPrivateKey.

        attributes is a set of attributes.  These are the extended
        information that is encrypted along with the private-key
        information.
-/
/-- RFC 5958 Section 7.1: "The PKCS #8 object inside this media type MUST be
DER-encoded PrivateKeyInfo." The DER covers the PrivateKeyInfo encoding, not
the octets inside its privateKey and publicKey strings (RFC 5208 Section 5:
the RSA contents "are a BER encoding"). -/
def Pkcs8MediaType (km : KeyMath) (reg : Charsets.Iso2022.Register) (v : OneAsymmetricKey)
    (b : Bytes) : Prop :=
  (oneAsymmetricKey km reg).Generated .der v b

/- RFC text (verbatim):
RFC 8017 Appendix C:
     -- When id-sha1, id-sha224, id-sha256, id-sha384, id-sha512,
     -- id-sha512-224, and id-sha512-256 are used in an
     -- AlgorithmIdentifier, the parameters (which are optional) SHOULD be
     -- omitted, but if present, they SHALL have a value of type NULL.
     -- However, implementations MUST accept AlgorithmIdentifier values
     -- both without parameters and with NULL parameters.

     -- Exception: When formatting the DigestInfoValue in EMSA-PKCS1-v1_5
     -- (see Section 9.2), the parameters field associated with id-sha1,
     -- id-sha224, id-sha256, id-sha384, id-sha512, id-sha512-224, and
-/
/-- RFC 8017 Appendix C, an ASN.1 comment: "When id-sha1, id-sha224,
id-sha256, id-sha384, id-sha512,
-- id-sha512-224, and id-sha512-256 are used in an
-- AlgorithmIdentifier, the parameters (which are optional) SHOULD be
-- omitted". RFC 8017 B.1: "should generally be omitted". -/
def HashParamsRecommended (h : AlgId) : Prop := digestOf h ≠ none → h.parameters = none

/- RFC text (verbatim):
RFC 8017 B.1:
  B.1.  Hash Functions

     Hash functions are used in the operations contained in Sections 7 and
     9.  Hash functions are deterministic, meaning that the output is
     completely determined by the input.  Hash functions take octet
     strings of variable length and generate fixed-length octet strings.
     The hash functions used in the operations contained in Sections 7 and
     9 should generally be collision-resistant.  This means that it is
     infeasible to find two distinct inputs to the hash function that
     produce the same output.  A collision-resistant hash function also
     has the desirable property of being one-way; this means that given an
     output, it is infeasible to find an input whose hash is the specified
     output.  In addition to the requirements, the hash function should
     yield a mask generation function (Appendix B.2) with pseudorandom
     output.

     Nine hash functions are given as examples for the encoding methods in
     this document: MD2 [RFC1319] (which was retired by [RFC6149]), MD5
     [RFC1321], SHA-1, SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224,
     and SHA-512/256 [SHS].  For the RSAES-OAEP encryption scheme and
     EMSA-PSS encoding method, only SHA-1, SHA-224, SHA-256, SHA-384, SHA-
     512, SHA-512/224, and SHA-512/256 are RECOMMENDED.  For the EMSA-
     PKCS1-v1_5 encoding method, SHA-224, SHA-256, SHA-384, SHA-512, SHA-
     512/224, and SHA-512/256 are RECOMMENDED for new applications.  MD2,
     MD5, and SHA-1 are recommended only for compatibility with existing
     applications based on PKCS #1 v1.5.

     The object identifiers id-md2, id-md5, id-sha1, id-sha224, id-sha256,
     id-sha384, id-sha512, id-sha512/224, and id-sha512/256 identify the
     respective hash functions:

         id-md2      OBJECT IDENTIFIER ::= {
             iso (1) member-body (2) us (840) rsadsi (113549)
             digestAlgorithm (2) 2
         }

         id-md5      OBJECT IDENTIFIER ::= {
             iso (1) member-body (2) us (840) rsadsi (113549)
             digestAlgorithm (2) 5
         }

         id-sha1    OBJECT IDENTIFIER ::= {
             iso(1) identified-organization(3) oiw(14) secsig(3)
              algorithms(2) 26
         }

         id-sha224    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 4
         }

         id-sha256    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 1
         }

         id-sha384    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 2
         }

         id-sha512    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 3
         }

         id-sha512-224    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 5
         }

         id-sha512-256    OBJECT IDENTIFIER ::= {
             joint-iso-itu-t (2) country (16) us (840) organization (1)
             gov (101) csor (3) nistalgorithm (4) hashalgs (2) 6
         }

     The parameters field associated with these OIDs in a value of type
     AlgorithmIdentifier SHALL have a value of type NULL.

     The parameters field associated with id-md2 and id-md5 in a value of
     type AlgorithmIdentifier shall have a value of type NULL.

     The parameters field associated with id-sha1, id-sha224, id-sha256,
     id-sha384, id-sha512, id-sha512/224, and id-sha512/256 should
     generally be omitted, but if present, it shall have a value of type
     NULL.

     This is to align with the definitions originally promulgated by NIST.
     For the SHA algorithms, implementations MUST accept
     AlgorithmIdentifier values both without parameters and with NULL
     parameters.

     Exception: When formatting the DigestInfoValue in EMSA-PKCS1-v1_5
     (see Section 9.2), the parameters field associated with id-sha1,
     id-sha224, id-sha256, id-sha384, id-sha512, id-sha512/224, and
     id-sha512/256 shall have a value of type NULL.  This is to maintain
     compatibility with existing implementations and with the numeric
     information values already published for EMSA-PKCS1-v1_5, which are
     also reflected in IEEE 1363a [IEEE1363A].

     Note: Version 1.5 of PKCS #1 also allowed for the use of MD4 in
     signature schemes.  The cryptanalysis of MD4 has progressed
     significantly in the intervening years.  For example, Dobbertin [MD4]
     demonstrated how to find collisions for MD4 and that the first two
     rounds of MD4 are not one-way [MD4FIRST].  Because of these results
     and others (e.g., [MD4LAST]), MD4 is NOT RECOMMENDED.

     Further advances have been made in the cryptanalysis of MD2 and MD5,
     especially after the findings of Stevens et al.  [PREFIX] on chosen-

     prefix collisions on MD5.  MD2 and MD5 should be considered
     cryptographically broken and removed from existing applications.
     This version of the standard supports MD2 and MD5 just for backwards-
     compatibility reasons.

     There have also been advances in the cryptanalysis of SHA-1.
     Particularly, the results of Wang et al.  [SHA1CRYPT] (which have
     been independently verified by M.  Cochran in his analysis [COCHRAN])
     on using a differential path to find collisions in SHA-1, which
     conclude that the security strength of the SHA-1 hashing algorithm is
     significantly reduced.  However, this reduction is not significant
     enough to warrant the removal of SHA-1 from existing applications,
     but its usage is only recommended for backwards-compatibility
     reasons.

     To address these concerns, only SHA-224, SHA-256, SHA-384, SHA-512,
     SHA-512/224, and SHA-512/256 are RECOMMENDED for new applications.
     As of today, the best (known) collision attacks against these hash
     functions are generic attacks with complexity 2L/2, where L is the
     bit length of the hash output.  For the signature schemes in this
     document, a collision attack is easily translated into a signature
     forgery.  Therefore, the value L / 2 should be at least equal to the
     desired security level in bits of the signature scheme (a security
     level of B bits means that the best attack has complexity 2B).  The
     same rule of thumb can be applied to RSAES-OAEP; it is RECOMMENDED
     that the bit length of the seed (which is equal to the bit length of
     the hash output) be twice the desired security level in bits.
-/
/-- RFC 8017 B.1 and RFC 6234: digest output lengths in octets. -/
def Digest.outputLength : Digest → Nat
  | .sha1 => 20
  | .sha224 | .sha512_224 => 28
  | .sha256 | .sha512_256 => 32
  | .sha384 => 48
  | .sha512 => 64

/- RFC text (verbatim):
RFC 8017 A.2.3:
  A.2.3.  RSASSA-PSS

     The object identifier id-RSASSA-PSS identifies the RSASSA-PSS
     encryption scheme.

         id-RSASSA-PSS    OBJECT IDENTIFIER ::= { pkcs-1 10 }

     The parameters field associated with this OID in a value of type
     AlgorithmIdentifier SHALL have a value of type RSASSA-PSS-params:

     RSASSA-PSS-params ::= SEQUENCE {
         hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
         maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
         saltLength         [2] INTEGER            DEFAULT 20,
         trailerField       [3] TrailerField       DEFAULT trailerFieldBC
     }

     The fields of type RSASSA-PSS-params have the following meanings:

     o  hashAlgorithm identifies the hash function.  It SHALL be an
        algorithm ID with an OID in the set OAEP-PSSDigestAlgorithms (see
        Appendix A.2.1).  The default hash function is SHA-1.

     o  maskGenAlgorithm identifies the mask generation function.  It
        SHALL be an algorithm ID with an OID in the set PKCS1MGFAlgorithms
        (see Appendix A.2.1).  The default mask generation function is
        MGF1 with SHA-1.  For MGF1 (and more generally, for other mask
        generation functions based on a hash function), it is RECOMMENDED
        that the underlying hash function be the same as the one
        identified by hashAlgorithm; see Note 2 in Section 9.1 for further
        comments.

     o  saltLength is the octet length of the salt.  It SHALL be an
        integer.  For a given hashAlgorithm, the default value of
        saltLength is the octet length of the hash value.  Unlike the
        other fields of type RSASSA-PSS-params, saltLength does not need
        to be fixed for a given RSA key pair.

     o  trailerField is the trailer field number, for compatibility with
        IEEE 1363a [IEEE1363A].  It SHALL be 1 for this version of the
        document, which represents the trailer field with hexadecimal
        value 0xbc.  Other trailer fields (including the trailer field
        HashID || 0xcc in IEEE 1363a) are not supported in this document.

         TrailerField ::= INTEGER { trailerFieldBC(1) }

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

         rSASSA-PSS-Default-Identifier    RSASSA-AlgorithmIdentifier ::= {
             algorithm   id-RSASSA-PSS,
             parameters  RSASSA-PSS-params : {
                 hashAlgorithm       sha1,
                 maskGenAlgorithm    mgf1SHA1,
                 saltLength          20,
                 trailerField        trailerFieldBC
             }
         }

         RSASSA-AlgorithmIdentifier ::= AlgorithmIdentifier {
             {PKCS1Algorithms}
         }

     Note: In some applications, the hash function underlying a signature
     scheme is identified separately from the rest of the operations in
     the signature scheme.  For instance, in PKCS #7 [RFC2315], a hash
     function identifier is placed before the message and a "digest
     encryption" algorithm identifier (indicating the rest of the
     operations) is carried with the signature.  In order for PKCS #7 to
     support the RSASSA-PSS signature scheme, an object identifier would
     need to be defined for the operations in RSASSA-PSS after the hash
     function (analogous to the RSAEncryption OID for the
     RSASSA-PKCS1-v1_5 scheme).  S/MIME Cryptographic Message Syntax (CMS)
     [RFC5652] takes a different approach.  Although a hash function
     identifier is placed before the message, an algorithm identifier for
     the full signature scheme may be carried with a CMS signature (this
     is done for DSA signatures).  Following this convention, the
     id-RSASSA-PSS OID can be used to identify RSASSA-PSS signatures in
     CMS.  Since CMS is considered the successor to PKCS #7 and new
     developments such as the addition of support for RSASSA-PSS will be
     pursued with respect to CMS rather than PKCS #7, an OID for the "rest
     of" RSASSA-PSS is not defined in this version of PKCS #1.

X.690 11.5:
  11.5      Set and sequence components with default value
  The encoding of a set value or sequence value shall not include an encoding for any component value which is equal to its
  default value.

RFC 4055 3.1:
  3.1.  RSASSA-PSS Public Keys

     When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
     MUST employ the RSASSA-PSS-params syntax.  The parameters may be
     either absent or present when used as subject public key information.
     The parameters MUST be present when used in the algorithm identifier
     associated with a signature value.

     When signing, it is RECOMMENDED that the parameters, except for
     possibly saltLength, remain fixed for all usages of a given RSA key
     pair.

        id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }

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
           the default hash function is SHA-1.  Implementations MUST
           support SHA-1 and MAY support any of the other one-way hash
           functions listed in Section 2.1.  Implementations that perform
           signature generation MUST omit the hashAlgorithm field when
           SHA-1 is used, indicating that the default algorithm was used.
           Implementations that perform signature validation MUST
           recognize both the sha1Identifier algorithm identifier and an
           absent hashAlgorithm field as an indication that SHA-1 was
           used.

        maskGenAlgorithm

           The maskGenAlgorithm field identifies the mask generation
           function.  The default mask generation function is MGF1 with
           SHA-1.  For MGF1, it is strongly RECOMMENDED that the
           underlying hash function be the same as the one identified by
           hashAlgorithm.  Implementations MUST support MGF1.  MGF1
           requires a one-way hash function that is identified in the
           parameters field of the MGF1 algorithm identifier.
           Implementations MUST support SHA-1 and MAY support any of the

           other one-way hash functions listed in section Section 2.1.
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

        saltLength

           The saltLength field is the octet length of the salt.  For a
           given hashAlgorithm, the recommended value of saltLength is the
           number of octets in the hash value.  Unlike the other fields of
           type RSASSA-PSS-params, saltLength does not need to be fixed
           for a given RSA key pair; a different value could be used for
           each RSASSA-PSS signature generated.

        trailerField

           The trailerField field is an integer.  It provides
           compatibility with IEEE Std 1363a-2004 [P1363A].  The value
           MUST be 1, which represents the trailer field with hexadecimal
           value 0xBC.  Other trailer fields, including the trailer field
           composed of HashID concatenated with 0xCC that is specified in
           IEEE Std 1363a, are not supported.  Implementations that
           perform signature generation MUST omit the trailerField field,
           indicating that the default trailer field value was used.
           Implementations that perform signature validation MUST
           recognize both a present trailerField field with value 1 and an
           absent trailerField field.

     If the default values of the hashAlgorithm, maskGenAlgorithm, and
     trailerField fields of RSASSA-PSS-params are used, then the algorithm
     identifier will have the following value:

        rSASSA-PSS-Default-Identifier  AlgorithmIdentifier  ::=  {
                             id-RSASSA-PSS, rSASSA-PSS-Default-Params }

        rSASSA-PSS-Default-Params RSASSA-PSS-Params ::= {
                             sha1Identifier, mgf1SHA1Identifier, 20, 1}
-/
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

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].

RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.

RFC 5915 4:
  4.  Other Considerations

     When generating a transfer encoding, generators SHOULD use
     Distinguished Encoding Rules (DER) [X.690] and receivers SHOULD be
     prepared to handle Basic Encoding Rules (BER) [X.690] and DER
     [X.690].

     Section 1 described a format for transporting EC private keys (i.e.,
     converting ECPrivateKey to PrivateKeyInfo [PKCS#8]); however, this
     format can also be used for local storage.

     Local storage of an unencrypted ECPrivateKey object is out of scope
     of this document.  However, one popular format uses the .pem file
     extension.  It is the PEM encoding, which is the Base64 encoding (see
     Section 4 of [RFC4648]), of the DER-encoded ECPrivateKey object that
     is sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----

     Another local storage format uses the .der file extension.  In this
     case, it is a DER [X.690] encoding of the ECPrivateKey object.

     Local storage of an encrypted ECPrivateKey object is out of scope of
     this document.  However, ECPrivateKey should be the format for the
     plaintext key being encrypted.  DER [X.690] encoding the ECPrivateKey
     will promote interoperability if the key is encrypted for transport
     to another party.  PEM encoding the DER-encoded ECPrivateKey is
     common; "Proc-Type:" and "DEK-INFO:" fields [RFC1421] followed by the
     DER-encoded ECPrivateKey are sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----
-/
/-- The SHOULD rules for a generator of OneAsymmetricKey: DER (RFC 5958
Section 2); version v1 when publicKey is absent ("version is set to v1"
(RFC 5958 Section 2); "else the version should be
-- v1" (RFC 5958 Appendix A)); for an EC key (any
named curve), the ECPrivateKey publicKey field (RFC 5915 Section 3, "SHOULD
always include") and DER for the inner ECPrivateKey (RFC 5915 Section 4,
"generators SHOULD use Distinguished Encoding Rules (DER)"); and for an
id-RSASSA-PSS key, `PssRecommended` on its parameters. -/
def OakRecommended (r : Rules) (v : OneAsymmetricKey) : Prop :=
  r = .der ∧ (v.raw.publicKey = none → v.raw.version = 0) ∧
  ((∃ x, classify v.raw.privateKeyAlgorithm.algorithm = .ec x) →
    ∃ t key, NodeEncodes .der t v.raw.privateKey ∧ EcPrivateKeyTlv .der t key ∧
      key.publicKey ≠ none) ∧
  ∀ params key pub, v.material = .rsaPss (some params) key pub → PssRecommended params

/- RFC text (verbatim):
RFC 5915 3:
  3.  Elliptic Curve Private Key Format

     This section gives the syntax for an EC private key.
     Computationally, an EC private key is an unsigned integer, but for
     representation, EC private key information SHALL have ASN.1 type
     ECPrivateKey:

     ECPrivateKey ::= SEQUENCE {
       version        INTEGER { ecPrivkeyVer1(1) } (ecPrivkeyVer1),
       privateKey     OCTET STRING,
       parameters [0] ECParameters {{ NamedCurve }} OPTIONAL,
       publicKey  [1] BIT STRING OPTIONAL
     }

     The fields of type ECPrivateKey have the following meanings:

     o  version specifies the syntax version number of the elliptic curve
        private key structure.  For this version of the document, it SHALL
        be set to ecPrivkeyVer1, which is of type INTEGER and whose value
        is one (1).

     o  privateKey is the private key.  It is an octet string of length
        ceiling (log2(n)/8) (where n is the order of the curve) obtained
        from the unsigned integer via the Integer-to-Octet-String-
        Primitive (I2OSP) defined in [RFC3447].

     o  parameters specifies the elliptic curve domain parameters
        associated to the private key.  The type ECParameters is discussed
        in [RFC5480].  As specified in [RFC5480], only the namedCurve
        CHOICE is permitted.  namedCurve is an object identifier that
        fully identifies the required values for a particular set of
        elliptic curve domain parameters.  Though the ASN.1 indicates that
        the parameters field is OPTIONAL, implementations that conform to
        this document MUST always include the parameters field.

     o  publicKey contains the elliptic curve public key associated with
        the private key in question.  The format of the public key is
        specified in Section 2.2 of [RFC5480].  Though the ASN.1 indicates
        publicKey is OPTIONAL, implementations that conform to this
        document SHOULD always include the publicKey field.  The publicKey
        field can be omitted when the public key has been distributed via
        another mechanism, which is beyond the scope of this document.
        Given the private key and the parameters, the public key can
        always be recomputed; this field exists as a convenience to the
        consumer.

RFC 5915 4:
  4.  Other Considerations

     When generating a transfer encoding, generators SHOULD use
     Distinguished Encoding Rules (DER) [X.690] and receivers SHOULD be
     prepared to handle Basic Encoding Rules (BER) [X.690] and DER
     [X.690].

     Section 1 described a format for transporting EC private keys (i.e.,
     converting ECPrivateKey to PrivateKeyInfo [PKCS#8]); however, this
     format can also be used for local storage.

     Local storage of an unencrypted ECPrivateKey object is out of scope
     of this document.  However, one popular format uses the .pem file
     extension.  It is the PEM encoding, which is the Base64 encoding (see
     Section 4 of [RFC4648]), of the DER-encoded ECPrivateKey object that
     is sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----

     Another local storage format uses the .der file extension.  In this
     case, it is a DER [X.690] encoding of the ECPrivateKey object.

     Local storage of an encrypted ECPrivateKey object is out of scope of
     this document.  However, ECPrivateKey should be the format for the
     plaintext key being encrypted.  DER [X.690] encoding the ECPrivateKey
     will promote interoperability if the key is encrypted for transport
     to another party.  PEM encoding the DER-encoded ECPrivateKey is
     common; "Proc-Type:" and "DEK-INFO:" fields [RFC1421] followed by the
     DER-encoded ECPrivateKey are sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----
-/
/-- RFC 5915 Sections 3 and 4 for a stand-alone ECPrivateKey. -/
def EcRecommended (r : Rules) (v : EcKeyValue) : Prop :=
  r = .der ∧ v.key.publicKey ≠ none

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
/-- RFC 5958 Section 2 and RFC 5915 Sections 3 and 4: a package's elements
have the same generator recommendations as individual keys. -/
def PackageRecommended (r : Rules) (vs : List OneAsymmetricKey) : Prop :=
  r = .der ∧ ∀ v ∈ vs, OakRecommended r v

/- RFC text (verbatim):
RFC 5958 3:
  3.  Encrypted Private Key Info

     This section gives the syntax for encrypted private-key information,
     which is used by [P12].

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

       EncryptedPrivateKeyInfo ::= SEQUENCE {
         encryptionAlgorithm  EncryptionAlgorithmIdentifier,
         encryptedData        EncryptedData }

       EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { CONTENT-ENCRYPTION,
                                            { KeyEncryptionAlgorithms } }

       EncryptedData ::= OCTET STRING

     The fields in EncryptedPrivateKeyInfo are used as follows:

     - encryptionAlgorithm identifies the algorithm under which the
       private-key information is encrypted.

     - encryptedData is the result of encrypting the private-key
       information  (i.e., the PrivateKeyInfo).

     The encryption process involves the following two steps:

     1. The private-key information is encoded, yielding an octet string.
        Generators SHOULD use DER [X.690] and receivers MUST support BER
        [X.690], which also includes DER [X.690].

     2. The result of step 1 is encrypted with the secret key to give an
        octet string, the result of the encryption process.
-/
/-- RFC 5958 Section 3, step 1: DER is recommended for the plaintext. -/
def EncryptedRecommended (plaintextRules : Rules) : Prop := plaintextRules = .der

/- RFC text (verbatim):
RFC 5958 3:
  3.  Encrypted Private Key Info

     This section gives the syntax for encrypted private-key information,
     which is used by [P12].

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

       EncryptedPrivateKeyInfo ::= SEQUENCE {
         encryptionAlgorithm  EncryptionAlgorithmIdentifier,
         encryptedData        EncryptedData }

       EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { CONTENT-ENCRYPTION,
                                            { KeyEncryptionAlgorithms } }

       EncryptedData ::= OCTET STRING

     The fields in EncryptedPrivateKeyInfo are used as follows:

     - encryptionAlgorithm identifies the algorithm under which the
       private-key information is encrypted.

     - encryptedData is the result of encrypting the private-key
       information  (i.e., the PrivateKeyInfo).

     The encryption process involves the following two steps:

     1. The private-key information is encoded, yielding an octet string.
        Generators SHOULD use DER [X.690] and receivers MUST support BER
        [X.690], which also includes DER [X.690].

     2. The result of step 1 is encrypted with the secret key to give an
        octet string, the result of the encryption process.
-/
/-- RFC 5958 Section 3, step 1, and the contained key's recommendations.
The DER obligation here concerns the octets that were encrypted. -/
def EncryptedPlaintextRecommended (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (dec : Decryption)
    (v : EncryptedPrivateKeyInfo) : Prop :=
  ∃ pt k, dec.decrypt v.encryptionAlgorithm v.encryptedData = some pt ∧
    (oneAsymmetricKey km reg).Generated .der k pt ∧ OakRecommended .der k

/-! ### Receivers -/

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
/-- RFC 5958 Section 2: "receivers MUST support BER [X.690], which also
includes DER". A conforming receiver of OneAsymmetricKey / PrivateKeyInfo is
a BER decoder. `reg` is the International Register as the receiver holds
it, for the string types that the entries of `Charsets.Iso2022.held` do not
define in full: it agrees with those entries and is sound. -/
def OakReceiver (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (dec : Bytes → Except Error OneAsymmetricKey) : Prop :=
  reg.Extends ∧ reg.Sound ∧ (oneAsymmetricKey km reg).Decoder .ber dec

/- RFC text (verbatim):
RFC 5958 2:
  2.  Asymmetric Key Package CMS Content Type

     The asymmetric key package CMS content type is used to transfer one
     or more plaintext asymmetric keys from one party to another.  An
     asymmetric key package MAY be encapsulated in one or more CMS
     protecting content types (see Section 4).  Earlier versions of this
     specification [RFC5208] did not specify a particular encoding rule
     set, but generators SHOULD use DER [X.690] and receivers MUST support
     BER [X.690], which also includes DER [X.690].

     The asymmetric key package content type has the following syntax:

       ct-asymmetric-key-package CONTENT-TYPE ::=
         { AsymmetricKeyPackage IDENTIFIED BY id-ct-KP-aKeyPackage }

       id-ct-KP-aKeyPackage OBJECT IDENTIFIER ::=
         { joint-iso-itu-t(2) country(16) us(840) organization(1)
           gov(101) dod(2) infosec(1) formats(2)
           key-package-content-types(78) 5
         }

       AsymmetricKeyPackage ::= SEQUENCE SIZE (1..MAX) OF OneAsymmetricKey

       OneAsymmetricKey ::= SEQUENCE {
         version                   Version,
         privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
         privateKey                PrivateKey,
         attributes            [0] Attributes OPTIONAL,
         ...,
         [[2: publicKey        [1] PublicKey OPTIONAL ]],
         ...
       }

       PrivateKeyInfo ::= OneAsymmetricKey

       -- PrivateKeyInfo is used by [P12].  If any items tagged as version
       -- 2 are used, the version must be v2, else the version should be
       -- v1.  When v1, PrivateKeyInfo is the same as it was in [RFC5208].

       Version ::= INTEGER { v1(0), v2(1) } (v1, ..., v2)

       PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { PUBLIC-KEY,
                                            { PrivateKeyAlgorithms } }

       PrivateKey ::= OCTET STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       PublicKey ::= BIT STRING
                          -- Content varies based on type of key.  The
                          -- algorithm identifier dictates the format of
                          -- the key.

       Attributes ::= SET OF Attribute { { OneAsymmetricKeyAttributes } }

     The AsymmetricKeyPackage contains one or more OneAsymmetricKey
     elements.

     The syntax of OneAsymmetricKey accommodates a version number, an
     indication of the asymmetric algorithm to be used with the private
     key, a private key, optional keying material attributes (e.g.,
     userCertificate from [X.520]), and an optional public key.  In
     general, either the public key or the certificate will be present.
     In very rare cases will both the public key and the certificate be
     present as this includes two copies of the public key.
     OneAsymmetricKey renames the PrivateKeyInfo syntax defined in
     [RFC5208].  The new name better reflects the ability to carry both
     private- and public-key components.  Backwards compatibility with the
     original PrivateKeyInfo is preserved via version number.  The fields
     in OneAsymmetricKey are used as follows:

     - version identifies the version of OneAsymmetricKey.  If publicKey
       is present, then version is set to v2 else version is set to v1.

     - privateKeyAlgorithm identifies the private-key algorithm and
       optionally contains parameters associated with the asymmetric key
       pair.  The algorithm is identified by an object identifier (OID)
       and the format of the parameters depends on the OID, but the
       PrivateKeyAlgorithms information object set restricts the

       permissible OIDs.  The value placed in
       privateKeyAlgorithmIdentifier is the value an originator would
       apply to indicate which algorithm is to be used with the private
       key.

     - privateKey is an OCTET STRING that contains the value of the
       private key.  The interpretation of the content is defined in the
       registration of the private-key algorithm.  For example, a DSA key
       is an INTEGER, an RSA key is represented as RSAPrivateKey as
       defined in [RFC3447], and an Elliptic Curve Cryptography (ECC) key
       is represented as ECPrivateKey as defined in [RFC5915].

     - attributes is OPTIONAL.  It contains information corresponding to
       the public key (e.g., certificates).  The attributes field uses the
       class ATTRIBUTE which is restricted by the
       OneAsymmetricKeyAttributes information object set.
       OneAsymmetricKeyAttributes is an open ended set in this document.
       Others documents can constrain these values.  Attributes from
       [RFC2985] MAY be supported.

     - publicKey is OPTIONAL.  When present, it contains the public key
       encoded in a BIT STRING.  The structure within the BIT STRING, if
       any, depends on the privateKeyAlgorithm.  For example, a DSA key is
       an INTEGER.  Note that RSA public keys are included in
       RSAPrivateKey (i.e., n and e are present), as per [RFC3447], and
       ECC public keys are included in ECPrivateKey (i.e., in the
       publicKey field), as per [RFC5915].
-/
/-- RFC 5958 Section 2, the same rule for AsymmetricKeyPackage. -/
def PackageReceiver (km : KeyMath) (reg : Charsets.Iso2022.Register)
    (dec : Bytes → Except Error (List OneAsymmetricKey)) : Prop :=
  reg.Extends ∧ reg.Sound ∧ (asymmetricKeyPackage km reg).Decoder .ber dec

/- RFC text (verbatim):
RFC 5958 3:
  3.  Encrypted Private Key Info

     This section gives the syntax for encrypted private-key information,
     which is used by [P12].

     Encrypted private-key information shall have ASN.1 type
     EncryptedPrivateKeyInfo:

       EncryptedPrivateKeyInfo ::= SEQUENCE {
         encryptionAlgorithm  EncryptionAlgorithmIdentifier,
         encryptedData        EncryptedData }

       EncryptionAlgorithmIdentifier ::= AlgorithmIdentifier
                                          { CONTENT-ENCRYPTION,
                                            { KeyEncryptionAlgorithms } }

       EncryptedData ::= OCTET STRING

     The fields in EncryptedPrivateKeyInfo are used as follows:

     - encryptionAlgorithm identifies the algorithm under which the
       private-key information is encrypted.

     - encryptedData is the result of encrypting the private-key
       information  (i.e., the PrivateKeyInfo).

     The encryption process involves the following two steps:

     1. The private-key information is encoded, yielding an octet string.
        Generators SHOULD use DER [X.690] and receivers MUST support BER
        [X.690], which also includes DER [X.690].

     2. The result of step 1 is encrypted with the secret key to give an
        octet string, the result of the encryption process.
-/
/-- RFC 5958 Section 3 step 1 imposes BER support on the plaintext, not
the outer EncryptedPrivateKeyInfo. The outer syntax has no specified
mandatory receiver encoding profile; both rule sets are represented. -/
def EpkiReceiver (reg : Charsets.Iso2022.Register)
    (dec : Bytes → Except Error EncryptedPrivateKeyInfo) : Prop :=
  reg.Extends ∧ reg.Sound ∧ ∃ r, (encryptedPrivateKeyInfo reg).Decoder r dec

/- RFC text (verbatim):
RFC 5915 4:
  4.  Other Considerations

     When generating a transfer encoding, generators SHOULD use
     Distinguished Encoding Rules (DER) [X.690] and receivers SHOULD be
     prepared to handle Basic Encoding Rules (BER) [X.690] and DER
     [X.690].

     Section 1 described a format for transporting EC private keys (i.e.,
     converting ECPrivateKey to PrivateKeyInfo [PKCS#8]); however, this
     format can also be used for local storage.

     Local storage of an unencrypted ECPrivateKey object is out of scope
     of this document.  However, one popular format uses the .pem file
     extension.  It is the PEM encoding, which is the Base64 encoding (see
     Section 4 of [RFC4648]), of the DER-encoded ECPrivateKey object that
     is sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----

     Another local storage format uses the .der file extension.  In this
     case, it is a DER [X.690] encoding of the ECPrivateKey object.

     Local storage of an encrypted ECPrivateKey object is out of scope of
     this document.  However, ECPrivateKey should be the format for the
     plaintext key being encrypted.  DER [X.690] encoding the ECPrivateKey
     will promote interoperability if the key is encrypted for transport
     to another party.  PEM encoding the DER-encoded ECPrivateKey is
     common; "Proc-Type:" and "DEK-INFO:" fields [RFC1421] followed by the
     DER-encoded ECPrivateKey are sandwiched between:

     -----BEGIN EC PRIVATE KEY-----
     -----END EC PRIVATE KEY-----
-/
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

/- RFC text (verbatim):
RFC 8410 10.3:
  10.3.  Examples of Ed25519 Private Key

     An example of an Ed25519 private key without the public key:

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The same item dumped as ASN.1 yields:

      0 30   46: SEQUENCE {
      2 02    1:   INTEGER 0
      5 30    5:   SEQUENCE {
      7 06    3:     OBJECT IDENTIFIER
               :       Ed 25519 signature algorithm { 1 3 101 112 }
               :     }
     12 04   34:   OCTET STRING
               :     04 20 D4 EE 72 DB F9 13 58 4A D5 B6 D8 F1 F7 69
               :     F8 AD 3A FE 7C 28 CB F1 D4 FB E0 97 A8 8F 44 75
               :     58 42
               :   }

     Note that the value of the private key is:

     D4 EE 72 DB F9 13 58 4A D5 B6 D8 F1 F7 69 F8 AD
     3A FE 7C 28 CB F1 D4 FB E0 97 A8 8F 44 75 58 42

     An example of the same Ed25519 private key encoded with an attribute
     and the public key:

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY-----

     The same item dumped as ASN.1 yields:

       0 114: SEQUENCE {
       2   1:   INTEGER 1
       5   5:   SEQUENCE {
       7   3:     OBJECT IDENTIFIER '1 3 101 112'
            :     }
      12  34:   OCTET STRING, encapsulates {
            :     04 20 D4 EE 72 DB F9 13 58 4A D5 B6 D8 F1 F7 69
            :     F8 AD 3A FE 7C 28 CB F1 D4 FB E0 97 A8 8F 44 75
            :     58 42
            :     }
      48  31:   [0] {
      50  29:     SEQUENCE {
      52  10:       OBJECT IDENTIFIER '1 2 840 113549 1 9 9 20'
      64  15:       SET {
      66  13:         UTF8String 'Curdle Chairs'
            :         }
            :       }
            :     }
     81  33:   [1] 00 19 BF 44 09 69 84 CD FE 85 41 BA C1 67 DC 3B
                   96 C8 50 86 AA 30 B6 B6 CB 0C 5C 38 AD 70 31 66
                   E1
            :   }
-/
private def exampleEd25519Seed : Bytes :=
  [0xD4, 0xEE, 0x72, 0xDB, 0xF9, 0x13, 0x58, 0x4A,
   0xD5, 0xB6, 0xD8, 0xF1, 0xF7, 0x69, 0xF8, 0xAD,
   0x3A, 0xFE, 0x7C, 0x28, 0xCB, 0xF1, 0xD4, 0xFB,
   0xE0, 0x97, 0xA8, 0x8F, 0x44, 0x75, 0x58, 0x42]

/- RFC text (verbatim):
RFC 8410 10.3:
  10.3.  Examples of Ed25519 Private Key

     An example of an Ed25519 private key without the public key:

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The same item dumped as ASN.1 yields:

      0 30   46: SEQUENCE {
      2 02    1:   INTEGER 0
      5 30    5:   SEQUENCE {
      7 06    3:     OBJECT IDENTIFIER
               :       Ed 25519 signature algorithm { 1 3 101 112 }
               :     }
     12 04   34:   OCTET STRING
               :     04 20 D4 EE 72 DB F9 13 58 4A D5 B6 D8 F1 F7 69
               :     F8 AD 3A FE 7C 28 CB F1 D4 FB E0 97 A8 8F 44 75
               :     58 42
               :   }

     Note that the value of the private key is:

     D4 EE 72 DB F9 13 58 4A D5 B6 D8 F1 F7 69 F8 AD
     3A FE 7C 28 CB F1 D4 FB E0 97 A8 8F 44 75 58 42

     An example of the same Ed25519 private key encoded with an attribute
     and the public key:

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY-----

     The same item dumped as ASN.1 yields:

       0 114: SEQUENCE {
       2   1:   INTEGER 1
       5   5:   SEQUENCE {
       7   3:     OBJECT IDENTIFIER '1 3 101 112'
            :     }
      12  34:   OCTET STRING, encapsulates {
            :     04 20 D4 EE 72 DB F9 13 58 4A D5 B6 D8 F1 F7 69
            :     F8 AD 3A FE 7C 28 CB F1 D4 FB E0 97 A8 8F 44 75
            :     58 42
            :     }
      48  31:   [0] {
      50  29:     SEQUENCE {
      52  10:       OBJECT IDENTIFIER '1 2 840 113549 1 9 9 20'
      64  15:       SET {
      66  13:         UTF8String 'Curdle Chairs'
            :         }
            :       }
            :     }
     81  33:   [1] 00 19 BF 44 09 69 84 CD FE 85 41 BA C1 67 DC 3B
                   96 C8 50 86 AA 30 B6 B6 CB 0C 5C 38 AD 70 31 66
                   E1
            :   }
-/
private def exampleEd25519Public : Bytes :=
  [0x19, 0xBF, 0x44, 0x09, 0x69, 0x84, 0xCD, 0xFE,
   0x85, 0x41, 0xBA, 0xC1, 0x67, 0xDC, 0x3B, 0x96,
   0xC8, 0x50, 0x86, 0xAA, 0x30, 0xB6, 0xB6, 0xCB,
   0x0C, 0x5C, 0x38, 0xAD, 0x70, 0x31, 0x66, 0xE1]

/- RFC text (verbatim):
RFC 8410 10.3:
  10.3.  Examples of Ed25519 Private Key

     An example of an Ed25519 private key without the public key:

     -----BEGIN PRIVATE KEY-----
     MC4CAQAwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     -----END PRIVATE KEY-----

     The same item dumped as ASN.1 yields:

      0 30   46: SEQUENCE {
      2 02    1:   INTEGER 0
      5 30    5:   SEQUENCE {
      7 06    3:     OBJECT IDENTIFIER
               :       Ed 25519 signature algorithm { 1 3 101 112 }
               :     }
     12 04   34:   OCTET STRING
               :     04 20 D4 EE 72 DB F9 13 58 4A D5 B6 D8 F1 F7 69
               :     F8 AD 3A FE 7C 28 CB F1 D4 FB E0 97 A8 8F 44 75
               :     58 42
               :   }

     Note that the value of the private key is:

     D4 EE 72 DB F9 13 58 4A D5 B6 D8 F1 F7 69 F8 AD
     3A FE 7C 28 CB F1 D4 FB E0 97 A8 8F 44 75 58 42

     An example of the same Ed25519 private key encoded with an attribute
     and the public key:

     -----BEGIN PRIVATE KEY-----
     MHICAQEwBQYDK2VwBCIEINTuctv5E1hK1bbY8fdp+K06/nwoy/HU++CXqI9EdVhC
     oB8wHQYKKoZIhvcNAQkJFDEPDA1DdXJkbGUgQ2hhaXJzgSEAGb9ECWmEzf6FQbrB
     Z9w7lshQhqowtrbLDFw4rXAxZuE=
     -----END PRIVATE KEY-----

     The same item dumped as ASN.1 yields:

       0 114: SEQUENCE {
       2   1:   INTEGER 1
       5   5:   SEQUENCE {
       7   3:     OBJECT IDENTIFIER '1 3 101 112'
            :     }
      12  34:   OCTET STRING, encapsulates {
            :     04 20 D4 EE 72 DB F9 13 58 4A D5 B6 D8 F1 F7 69
            :     F8 AD 3A FE 7C 28 CB F1 D4 FB E0 97 A8 8F 44 75
            :     58 42
            :     }
      48  31:   [0] {
      50  29:     SEQUENCE {
      52  10:       OBJECT IDENTIFIER '1 2 840 113549 1 9 9 20'
      64  15:       SET {
      66  13:         UTF8String 'Curdle Chairs'
            :         }
            :       }
            :     }
     81  33:   [1] 00 19 BF 44 09 69 84 CD FE 85 41 BA C1 67 DC 3B
                   96 C8 50 86 AA 30 B6 B6 CB 0C 5C 38 AD 70 31 66
                   E1
            :   }
-/
private def exampleEd25519Algorithm : Node :=
  .cons ⟨.universal, 16⟩ [.prim ⟨.universal, 6⟩ oidEd25519.content]

/-- RFC 8410 section 10.3: PrivateKeyInfo with no public key. -/
example :
    (Node.cons ⟨.universal, 16⟩ [
      .prim ⟨.universal, 2⟩ [0], exampleEd25519Algorithm,
      .prim ⟨.universal, 4⟩ ([4, 32] ++ exampleEd25519Seed)]).encode =
    ([0x30, 0x2E, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03,
      0x2B, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20] ++ exampleEd25519Seed) := by
  decide +kernel

/-- RFC 8410 section 10.3: version two with the Curdle Chairs attribute
and public key, exactly as encoded in the second published example. -/
example :
    (Node.cons ⟨.universal, 16⟩ [
      .prim ⟨.universal, 2⟩ [1], exampleEd25519Algorithm,
      .prim ⟨.universal, 4⟩ ([4, 32] ++ exampleEd25519Seed),
      .cons ⟨.contextSpecific, 0⟩ [
        .cons ⟨.universal, 16⟩ [
          .prim ⟨.universal, 6⟩ (Oid.content ⟨[1, 2, 840, 113549, 1, 9, 9, 20]⟩),
          .cons ⟨.universal, 17⟩ [.prim ⟨.universal, 12⟩ "Curdle Chairs".toUTF8.toList]]],
      .prim ⟨.contextSpecific, 1⟩ (0 :: exampleEd25519Public)]).encode =
    ([0x30, 0x72, 0x02, 0x01, 0x01, 0x30, 0x05, 0x06, 0x03,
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

end Keys
