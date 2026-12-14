import Keys.Spec.ProtoSpec.Tail5

section

namespace Keys

open Asn1Spec (Node Rules NodeEncodes Oid OidNode NullNode UIntNode IntNode OctetStr BitStr SetOfOrder CharacterContent DefaultComp bigEndian)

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


end Keys

end
