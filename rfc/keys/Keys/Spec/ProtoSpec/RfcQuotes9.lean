/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 9 of 11). -/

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

