/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 2 of 11). -/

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

