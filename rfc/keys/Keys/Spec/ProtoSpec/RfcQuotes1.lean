/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 1 of 11). -/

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

/- States no RFC rule: octet strings. -/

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

