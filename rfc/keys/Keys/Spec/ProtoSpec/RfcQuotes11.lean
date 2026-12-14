/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 11 of 11). -/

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

