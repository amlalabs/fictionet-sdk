/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 3 of 11). -/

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
X.690 8.8.2:
  8.8.2        The contents octets shall not contain any octets.
        NOTE – The length octet is zero.

  EXAMPLE
  If of type NULL, the NULL value can be encoded as:
               Null Length
               0516 0016
-/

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

