import Keys.Spec.ProtoSpec

section

namespace Keys

open Asn1Spec (Node Rules NodeEncodes Oid OidNode NullNode UIntNode IntNode OctetStr BitStr SetOfOrder CharacterContent DefaultComp bigEndian)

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


end Keys

end
