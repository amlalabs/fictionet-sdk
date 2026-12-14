import Keys.Spec.ProtoSpec.Tail1

section

namespace Keys

open Asn1Spec (Node Rules NodeEncodes Oid OidNode NullNode UIntNode IntNode OctetStr BitStr SetOfOrder CharacterContent DefaultComp bigEndian)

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


end Keys

end
