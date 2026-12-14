/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 10 of 11). -/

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

