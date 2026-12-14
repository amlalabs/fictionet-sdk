/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 8 of 11). -/

/- RFC text (verbatim):
RFC 8032 5.1:
     +-----------+-------------------------------------------------------+
     | Parameter | Value                                                 |
     +-----------+-------------------------------------------------------+
     |     p     | p of edwards25519 in [RFC7748] (i.e., 2^255 - 19)     |
     |     b     | 256                                                   |
     |  encoding | 255-bit little-endian encoding of {0, 1, ..., p-1}    |
     |  of GF(p) |                                                       |
     |    H(x)   | SHA-512(dom2(phflag,context)||x) [RFC6234]            |
     |     c     | base 2 logarithm of cofactor of edwards25519 in       |
     |           | [RFC7748] (i.e., 3)                                   |
     |     n     | 254                                                   |
     |     d     | d of edwards25519 in [RFC7748] (i.e., -121665/121666  |
     |           | = 370957059346694393431380835087545651895421138798432 |
     |           | 19016388785533085940283555)                           |
     |     a     | -1                                                    |
     |     B     | (X(P),Y(P)) of edwards25519 in [RFC7748] (i.e., (1511 |
     |           | 22213495354007725011514095885315114540126930418572060 |
     |           | 46113283949847762202, 4631683569492647816942839400347 |
     |           | 5163141307993866256225615783033603165251855960))      |
     |     L     | order of edwards25519 in [RFC7748] (i.e.,             |
     |           | 2^252+27742317777372353535851937790883648493).        |
     |   PH(x)   | x (i.e., the identity function)                       |
     +-----------+-------------------------------------------------------+

                        Table 1: Parameters of Ed25519

     For Ed25519, dom2(f,c) is the empty string.  The phflag value is
     irrelevant.  The context (if present at all) MUST be empty.  This
     causes the scheme to be one and the same with the Ed25519 scheme
     published earlier.

     For Ed25519ctx, phflag=0.  The context input SHOULD NOT be empty.

     For Ed25519ph, phflag=1 and PH is SHA512 instead.  That is, the input
     is hashed using SHA-512 before signing with Ed25519.

     Value of context is set by the signer and verifier (maximum of 255
     octets; the default is empty string, except for Ed25519, which can't
     have context) and has to match octet by octet for verification to be
     successful.

     The curve used is equivalent to Curve25519 [CURVE25519], under a
     change of coordinates, which means that the difficulty of the
     discrete logarithm problem is the same as for Curve25519.

RFC 8032 5.2:
     |     b     | 456                                                   |
     |  encoding | 455-bit little-endian encoding of {0, 1, ..., p-1}    |
     |  of GF(p) |                                                       |
     |    H(x)   | SHAKE256(dom4(phflag,context)||x, 114)                |
     |   phflag  | 0                                                     |
     |     c     | base 2 logarithm of cofactor of edwards448 in         |
     |           | [RFC7748] (i.e., 2)                                   |
     |     n     | 447                                                   |
     |     d     | d of edwards448 in [RFC7748] (i.e., -39081)           |
     |     a     | 1                                                     |
     |     B     | (X(P),Y(P)) of edwards448 in [RFC7748] (i.e., (224580 |
     |           | 04029592430018760433409989603624678964163256413424612 |
     |           | 54616869504154674060329090291928693579532825780320751 |
     |           | 46446173674602635247710, 2988192100784814926760179304 |
     |           | 43930673437544040154080242095928241372331506189835876 |
     |           | 00353687865541878473398230323350346250053154506283266 |
     |           | 0))                                                   |
     |     L     | order of edwards448 in [RFC7748] (i.e., 2^446 - 13818 |
     |           | 06680989511535200738674851542688033669247488217860989 |
     |           | 4547503885).                                          |
     |   PH(x)   | x (i.e., the identity function)                       |
     +-----------+-------------------------------------------------------+

                         Table 2: Parameters of Ed448

     Ed448ph is the same but with PH being SHAKE256(x, 64) and phflag
     being 1, i.e., the input is hashed before signing with Ed448 with a
     hash constant modified.

     Value of context is set by signer and verifier (maximum of 255
     octets; the default is empty string) and has to match octet by octet
     for verification to be successful.

     The curve is equivalent to Ed448-Goldilocks under change of the
     basepoint, which preserves difficulty of the discrete logarithm.
-/

/- RFC text (verbatim):
RFC 8032 5.1:
     +-----------+-------------------------------------------------------+
     | Parameter | Value                                                 |
     +-----------+-------------------------------------------------------+
     |     p     | p of edwards25519 in [RFC7748] (i.e., 2^255 - 19)     |
     |     b     | 256                                                   |
     |  encoding | 255-bit little-endian encoding of {0, 1, ..., p-1}    |
     |  of GF(p) |                                                       |
     |    H(x)   | SHA-512(dom2(phflag,context)||x) [RFC6234]            |
     |     c     | base 2 logarithm of cofactor of edwards25519 in       |
     |           | [RFC7748] (i.e., 3)                                   |
     |     n     | 254                                                   |
     |     d     | d of edwards25519 in [RFC7748] (i.e., -121665/121666  |
     |           | = 370957059346694393431380835087545651895421138798432 |
     |           | 19016388785533085940283555)                           |
     |     a     | -1                                                    |
     |     B     | (X(P),Y(P)) of edwards25519 in [RFC7748] (i.e., (1511 |
     |           | 22213495354007725011514095885315114540126930418572060 |
     |           | 46113283949847762202, 4631683569492647816942839400347 |
     |           | 5163141307993866256225615783033603165251855960))      |
     |     L     | order of edwards25519 in [RFC7748] (i.e.,             |
     |           | 2^252+27742317777372353535851937790883648493).        |
     |   PH(x)   | x (i.e., the identity function)                       |
     +-----------+-------------------------------------------------------+

                        Table 1: Parameters of Ed25519

     For Ed25519, dom2(f,c) is the empty string.  The phflag value is
     irrelevant.  The context (if present at all) MUST be empty.  This
     causes the scheme to be one and the same with the Ed25519 scheme
     published earlier.

     For Ed25519ctx, phflag=0.  The context input SHOULD NOT be empty.

     For Ed25519ph, phflag=1 and PH is SHA512 instead.  That is, the input
     is hashed using SHA-512 before signing with Ed25519.

     Value of context is set by the signer and verifier (maximum of 255
     octets; the default is empty string, except for Ed25519, which can't
     have context) and has to match octet by octet for verification to be
     successful.

     The curve used is equivalent to Curve25519 [CURVE25519], under a
     change of coordinates, which means that the difficulty of the
     discrete logarithm problem is the same as for Curve25519.
-/

/- RFC text (verbatim):
RFC 8032 5.2:
     |     b     | 456                                                   |
     |  encoding | 455-bit little-endian encoding of {0, 1, ..., p-1}    |
     |  of GF(p) |                                                       |
     |    H(x)   | SHAKE256(dom4(phflag,context)||x, 114)                |
     |   phflag  | 0                                                     |
     |     c     | base 2 logarithm of cofactor of edwards448 in         |
     |           | [RFC7748] (i.e., 2)                                   |
     |     n     | 447                                                   |
     |     d     | d of edwards448 in [RFC7748] (i.e., -39081)           |
     |     a     | 1                                                     |
     |     B     | (X(P),Y(P)) of edwards448 in [RFC7748] (i.e., (224580 |
     |           | 04029592430018760433409989603624678964163256413424612 |
     |           | 54616869504154674060329090291928693579532825780320751 |
     |           | 46446173674602635247710, 2988192100784814926760179304 |
     |           | 43930673437544040154080242095928241372331506189835876 |
     |           | 00353687865541878473398230323350346250053154506283266 |
     |           | 0))                                                   |
     |     L     | order of edwards448 in [RFC7748] (i.e., 2^446 - 13818 |
     |           | 06680989511535200738674851542688033669247488217860989 |
     |           | 4547503885).                                          |
     |   PH(x)   | x (i.e., the identity function)                       |
     +-----------+-------------------------------------------------------+

                         Table 2: Parameters of Ed448

     Ed448ph is the same but with PH being SHAKE256(x, 64) and phflag
     being 1, i.e., the input is hashed before signing with Ed448 with a
     hash constant modified.

     Value of context is set by signer and verifier (maximum of 255
     octets; the default is empty string) and has to match octet by octet
     for verification to be successful.

     The curve is equivalent to Ed448-Goldilocks under change of the
     basepoint, which preserves difficulty of the discrete logarithm.
-/

/- RFC text (verbatim):
RFC 8032 5.1.2:
  5.1.2.  Encoding

     All values are coded as octet strings, and integers are coded using
     little-endian convention, i.e., a 32-octet string h h[0],...h[31]
     represents the integer h[0] + 2^8 * h[1] + ... + 2^248 * h[31].

     A curve point (x,y), with coordinates in the range 0 <= x,y < p, is
     coded as follows.  First, encode the y-coordinate as a little-endian
     string of 32 octets.  The most significant bit of the final octet is
     always zero.  To form the encoding of the point, copy the least
     significant bit of the x-coordinate to the most significant bit of
     the final octet.

RFC 8032 5.2.2:
  5.2.2.  Encoding

     All values are coded as octet strings, and integers are coded using
     little-endian convention, i.e., a 57-octet string h h[0],...h[56]
     represents the integer h[0] + 2^8 * h[1] + ... + 2^448 * h[56].

     A curve point (x,y), with coordinates in the range 0 <= x,y < p, is
     coded as follows.  First, encode the y-coordinate as a little-endian
     string of 57 octets.  The final octet is always zero.  To form the
     encoding of the point, copy the least significant bit of the
     x-coordinate to the most significant bit of the final octet.
-/

/- RFC text (verbatim):
RFC 8032 5.1.5:
  5.1.5.  Key Generation

     The private key is 32 octets (256 bits, corresponding to b) of
     cryptographically secure random data.  See [RFC4086] for a discussion
     about randomness.

     The 32-byte public key is generated by the following steps.

     1.  Hash the 32-byte private key using SHA-512, storing the digest in
         a 64-octet large buffer, denoted h.  Only the lower 32 bytes are
         used for generating the public key.

     2.  Prune the buffer: The lowest three bits of the first octet are
         cleared, the highest bit of the last octet is cleared, and the
         second highest bit of the last octet is set.

     3.  Interpret the buffer as the little-endian integer, forming a
         secret scalar s.  Perform a fixed-base scalar multiplication
         [s]B.

     4.  The public key A is the encoding of the point [s]B.  First,
         encode the y-coordinate (in the range 0 <= y < p) as a little-
         endian string of 32 octets.  The most significant bit of the
         final octet is always zero.  To form the encoding of the point
         [s]B, copy the least significant bit of the x coordinate to the
         most significant bit of the final octet.  The result is the
         public key.
-/

/- RFC text (verbatim):
RFC 8032 5.2.5:
  5.2.5.  Key Generation

     The private key is 57 octets (456 bits, corresponding to b) of
     cryptographically secure random data.  See [RFC4086] for a discussion
     about randomness.

     The 57-byte public key is generated by the following steps:

     1.  Hash the 57-byte private key using SHAKE256(x, 114), storing the
         digest in a 114-octet large buffer, denoted h.  Only the lower 57
         bytes are used for generating the public key.

     2.  Prune the buffer: The two least significant bits of the first
         octet are cleared, all eight bits the last octet are cleared, and
         the highest bit of the second to last octet is set.

     3.  Interpret the buffer as the little-endian integer, forming a
         secret scalar s.  Perform a known-base-point scalar
         multiplication [s]B.

     4.  The public key A is the encoding of the point [s]B.  First encode
         the y-coordinate (in the range 0 <= y < p) as a little-endian
         string of 57 octets.  The most significant bit of the final octet
         is always zero.  To form the encoding of the point [s]B, copy the
         least significant bit of the x coordinate to the most significant
         bit of the final octet.  The result is the public key.
-/

/- RFC text (verbatim):
SEC 1 3.2.1:
  3.2.1   Elliptic Curve Key Pair Generation Primitive

  Elliptic curve key pairs should be generated as follows:
  Input: Valid elliptic curve domain parameters T = (p, a, b, G, n, h) or (m, f (x), a, b, G, n, h).
  Output: An elliptic curve key pair (d, Q) associated with T .
  Actions: Generate an elliptic curve key pair as follows:

     1. Randomly or pseudorandomly select an integer d in the interval [1, n − 1].
     2. Compute Q = dG.
     3. Output (d, Q).

RFC 7748 6:
  6.  Diffie-Hellman

  6.1.  Curve25519

     The X25519 function can be used in an Elliptic Curve Diffie-Hellman
     (ECDH) protocol as follows:

     Alice generates 32 random bytes in a[0] to a[31] and transmits K_A =
     X25519(a, 9) to Bob, where 9 is the u-coordinate of the base point
     and is encoded as a byte with value 9, followed by 31 zero bytes.

     Bob similarly generates 32 random bytes in b[0] to b[31], computes
     K_B = X25519(b, 9), and transmits it to Alice.

     Using their generated values and the received input, Alice computes
     X25519(a, K_B) and Bob computes X25519(b, K_A).

     Both now share K = X25519(a, X25519(b, 9)) = X25519(b, X25519(a, 9))
     as a shared secret.  Both MAY check, without leaking extra
     information about the value of K, whether K is the all-zero value and
     abort if so (see below).  Alice and Bob can then use a key-derivation
     function that includes K, K_A, and K_B to derive a symmetric key.

     The check for the all-zero value results from the fact that the
     X25519 function produces that value if it operates on an input
     corresponding to a point with small order, where the order divides
     the cofactor of the curve (see Section 7).  The check may be
     performed by ORing all the bytes together and checking whether the
     result is zero, as this eliminates standard side-channels in software
     implementations.

     Test vector:

     Alice's private key, a:
       77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a
     Alice's public key, X25519(a, 9):
       8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a
     Bob's private key, b:
       5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb
     Bob's public key, X25519(b, 9):
       de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f
     Their shared secret, K:
       4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742

  6.2.  Curve448

     The X448 function can be used in an ECDH protocol very much like the
     X25519 function.

     If X448 is to be used, the only differences are that Alice and Bob
     generate 56 random bytes (not 32) and calculate K_A = X448(a, 5) or
     K_B = X448(b, 5), where 5 is the u-coordinate of the base point and
     is encoded as a byte with value 5, followed by 55 zero bytes.

     As with X25519, both sides MAY check, without leaking extra
     information about the value of K, whether the resulting shared K is
     the all-zero value and abort if so.

     Test vector:

     Alice's private key, a:
       9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28d
       d9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b
     Alice's public key, X448(a, 5):
       9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c
       22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0
     Bob's private key, b:
       1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d
       6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d
     Bob's public key, X448(b, 5):
       3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b430
       27d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609
     Their shared secret, K:
       07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282b
       b60c0b56fd2464c335543936521c24403085d59a449a5037514a879d
-/

/- States no RFC rule: an alternative presentation of the key mathematics must agree with the definitions above; states no rule of its own. -/

/- States no RFC rule: the key mathematics of this spec as a KeyMath. -/

/- RFC text (verbatim):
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

