/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 4 of 11). -/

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

