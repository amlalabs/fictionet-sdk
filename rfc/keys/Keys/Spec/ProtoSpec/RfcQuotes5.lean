/-! Verbatim RFC quotes extracted from `Keys/Spec/ProtoSpec.lean` (part 5 of 11). -/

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
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase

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

/- States no RFC rule: the algorithm families of this spec, by OID; each OID is quoted on its own definition. -/

/- States no RFC rule: sorts an algorithm OID into its family; each OID is quoted on its own definition. -/

/- States no RFC rule: one error code per rule; the RFCs define no error codes. -/

/- States no RFC rule: combines the MUST rules of an encoding layer; the rules are quoted where they are stated. -/

/- States no RFC rule: combines the checks a decoder may make; the rules are quoted where they are stated. -/

/- RFC text (verbatim):
RFC 6234 3:
  3.  Operations on Words

     The following logical operators will be applied to words in all four
     hash operations specified herein.  SHA-224 and SHA-256 operate on
     32-bit words while SHA-384 and SHA-512 operate on 64-bit words.

     In the operations below, x<<n is obtained as follows: discard the
     leftmost n bits of x and then pad the result with n zeroed bits on
     the right (the result will still be the same number of bits).
     Similarly, x>>n is obtained as follows: discard the rightmost n bits
     of x and then prepend the result with n zeroed bits on the left (the
     result will still be the same number of bits).

     a. Bitwise logical word operations

           X AND Y  =  bitwise logical "and" of  X and Y.

           X OR Y   =  bitwise logical "inclusive-or" of X and Y.

           X XOR Y  =  bitwise logical "exclusive-or" of X and Y.

           NOT X    =  bitwise logical "complement" of X.

           Example:
                    01101100101110011101001001111011
              XOR   01100101110000010110100110110111
                    --------------------------------
                =   00001001011110001011101111001100

     b. The operation X + Y is defined as follows: words X and Y represent
        w-bit integers x and y, where 0 <= x < 2^w and 0 <= y < 2^w.  For
        positive integers n and m, let

           n mod m

        be the remainder upon dividing n by m.  Compute

           z  =  (x + y) mod 2^w.

        Then 0 <= z < 2^w.  Convert z to a word, Z, and define Z = X + Y.

     c. The right shift operation SHR^n(x), where x is a w-bit word and n
        is an integer with 0 <= n < w, is defined by

           SHR^n(x) = x>>n

     d. The rotate right (circular right shift) operation ROTR^n(x), where
        x is a w-bit word and n is an integer with 0 <= n < w, is defined
        by

           ROTR^n(x) = (x>>n) OR (x<<(w-n))

     e. The rotate left (circular left shift) operation ROTL^n(x), where x
        is a w-bit word and n is an integer with 0 <= n < w, is defined by

           ROTL^n(X) = (x<<n) OR (x>>(w-n))

        Note the following equivalence relationships, where w is fixed in
        each relationship:

           ROTL^n(x) = ROTR^(w-n)(x)

           ROTR^n(x) = ROTL^(w-n)(x)
-/

/- RFC text (verbatim):
RFC 6234 5.2:
  5.2.  SHA-384 and SHA-512

     SHA-384 and SHA-512 each use six logical functions, where each
     function operates on 64-bit words, which are represented as x, y, and
     z.  The result of each function is a new 64-bit word.

        CH( x, y, z) = (x AND y) XOR ( (NOT x) AND z)

        MAJ( x, y, z) = (x AND y) XOR (x AND z) XOR (y AND z)

        BSIG0(x) = ROTR^28(x) XOR ROTR^34(x) XOR ROTR^39(x)

        BSIG1(x) = ROTR^14(x) XOR ROTR^18(x) XOR ROTR^41(x)

        SSIG0(x) = ROTR^1(x) XOR ROTR^8(x) XOR SHR^7(x)

        SSIG1(x) = ROTR^19(x) XOR ROTR^61(x) XOR SHR^6(x)

     SHA-384 and SHA-512 use the same sequence of eighty constant 64-bit
     words, K0, K1, ... K79.  These words represent the first 64 bits of
     the fractional parts of the cube roots of the first eighty prime
     numbers.  In hex, these constant words are as follows (from left to
     right):

     428a2f98d728ae22 7137449123ef65cd b5c0fbcfec4d3b2f e9b5dba58189dbbc
     3956c25bf348b538 59f111f1b605d019 923f82a4af194f9b ab1c5ed5da6d8118
     d807aa98a3030242 12835b0145706fbe 243185be4ee4b28c 550c7dc3d5ffb4e2
     72be5d74f27b896f 80deb1fe3b1696b1 9bdc06a725c71235 c19bf174cf692694
     e49b69c19ef14ad2 efbe4786384f25e3 0fc19dc68b8cd5b5 240ca1cc77ac9c65
     2de92c6f592b0275 4a7484aa6ea6e483 5cb0a9dcbd41fbd4 76f988da831153b5
     983e5152ee66dfab a831c66d2db43210 b00327c898fb213f bf597fc7beef0ee4
     c6e00bf33da88fc2 d5a79147930aa725 06ca6351e003826f 142929670a0e6e70
     27b70a8546d22ffc 2e1b21385c26c926 4d2c6dfc5ac42aed 53380d139d95b3df
     650a73548baf63de 766a0abb3c77b2a8 81c2c92e47edaee6 92722c851482353b
     a2bfe8a14cf10364 a81a664bbc423001 c24b8b70d0f89791 c76c51a30654be30
     d192e819d6ef5218 d69906245565a910 f40e35855771202a 106aa07032bbd1b8
     19a4c116b8d2d0c8 1e376c085141ab53 2748774cdf8eeb99 34b0bcb5e19b48a8
     391c0cb3c5c95a63 4ed8aa4ae3418acb 5b9cca4f7763e373 682e6ff3d6b2b8a3
     748f82ee5defb2fc 78a5636f43172f60 84c87814a1f0ab72 8cc702081a6439ec
     90befffa23631e28 a4506cebde82bde9 bef9a3f7b2c67915 c67178f2e372532b
     ca273eceea26619c d186b8c721c0c207 eada7dd6cde0eb1e f57d4f7fee6ed178
     06f067aa72176fba 0a637dc5a2c898a6 113f9804bef90dae 1b710b35131c471b
     28db77f523047d84 32caab7b40c72493 3c9ebe0a15c9bebc 431d67c49c100d4c
     4cc5d4becb3e42b6 597f299cfc657e2a 5fcb6fab3ad6faec 6c44198c4a475817
-/

/- RFC text (verbatim):
RFC 6234 6.3:
  6.3.  SHA-384 and SHA-512 Initialization

     For SHA-384, the initial hash value, H(0), consists of the following
     eight 64-bit words, in hex.  These words were obtained by taking the
     first 64 bits of the fractional parts of the square roots of the
     ninth through sixteenth prime numbers.

           H(0)0 = cbbb9d5dc1059ed8
           H(0)1 = 629a292a367cd507
           H(0)2 = 9159015a3070dd17
           H(0)3 = 152fecd8f70e5939
           H(0)4 = 67332667ffc00b31
           H(0)5 = 8eb44a8768581511
           H(0)6 = db0c2e0d64f98fa7
           H(0)7 = 47b5481dbefa4fa4

     For SHA-512, the initial hash value, H(0), consists of the following
     eight 64-bit words, in hex.  These words were obtained by taking the
     first 64 bits of the fractional parts of the square roots of the
     first eight prime numbers.

           H(0)0 = 6a09e667f3bcc908
           H(0)1 = bb67ae8584caa73b
           H(0)2 = 3c6ef372fe94f82b
           H(0)3 = a54ff53a5f1d36f1
           H(0)4 = 510e527fade682d1
           H(0)5 = 9b05688c2b3e6c1f
           H(0)6 = 1f83d9abfb41bd6b
           H(0)7 = 5be0cd19137e2179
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

/- States no RFC rule: Keccak round constants as printed in RFC 8032 Appendix A (sha3_transform); the Python library text is not quoted here. -/

/- States no RFC rule: Keccak round as printed in RFC 8032 Appendix A (sha3_transform); the Python library text is not quoted here. -/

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

/- States no RFC rule: the key families whose mathematics is stated below. -/

/- States no RFC rule: modular exponentiation. -/

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase

RFC 8032 5.1.1:
  5.1.1.  Modular Arithmetic

     For advice on how to implement arithmetic modulo p = 2^255 - 19
     efficiently and securely, see Curve25519 [CURVE25519].  For inversion
     modulo p, it is recommended to use the identity x^-1 = x^(p-2) (mod
     p).  Inverting zero should never happen, as it would require invalid
     input, which would have been detected before, or would be a
     calculation error.

     For point decoding or "decompression", square roots modulo p are
     needed.  They can be computed using the Tonelli-Shanks algorithm or
     the special case for p = 5 (mod 8).  To find a square root of a,
     first compute the candidate root x = a^((p+3)/8) (mod p).  Then there
     are three cases:

        x^2 = a (mod p).  Then x is a square root.

        x^2 = -a (mod p).  Then 2^((p-1)/4) * x is a square root.

        a is not a square modulo p.
-/

/- RFC text (verbatim):
SEC 1 2.3.7:
  2.3.7     Integer-to-Octet-String Conversion

  Integers should be converted to octet strings as described in this section. Informally the idea is to
  represent the integer in binary then convert the resulting bit string to an octet string. Formally
  the conversion routine is specified as follows:
  Input: A non-negative integer x together with the desired length mlen of the octet string. It must
  be the case that:
                                           28(mlen) > x.

  Output: An octet string M of length mlen octets.
  Actions: Convert x = xmlen−1 28(mlen−1) + xmlen−2 28(mlen−2) + · · · + x1 28 + x0 represented in base
  28 = 256 to an octet string M = M0 M1 . . . Mmlen−1 as follows:

     1. For 0 ≤ i ≤ mlen − 1, set:
                                                   Mi = xmlen−1−i .

     2. Output M .

  §2 Mathematical Foundations                                                                   Page 13 of 138
  2.3 Data Types and Conversions                                                          SEC 1 Ver. 2.0

RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
     resistance to implementation fingerprinting.

     Implementations MUST accept non-canonical values and process them as
     if they had been reduced modulo the field prime.  The non-canonical
     values are 2^255 - 19 through 2^255 - 1 for X25519 and 2^448 - 2^224
     - 1 through 2^448 - 1 for X448.

     The following functions implement this in Python, although the Python
     code is not intended to be performant nor side-channel free.  Here,
     the "bits" parameter should be set to 255 for X25519 and 448 for
     X448:

     <CODE BEGINS>
     def decodeLittleEndian(b, bits):
         return sum([b[i] << 8*i for i in range((bits+7)/8)])

     def decodeUCoordinate(u, bits):
         u_list = [ord(b) for b in u]
         # Ignore any unused bits.
         if bits % 8:
             u_list[-1] &= (1<<(bits%8))-1
         return decodeLittleEndian(u_list, bits)

     def encodeUCoordinate(u, bits):
         u = u % p
         return ''.join([chr((u >> 8*i) & 0xff)
                         for i in range((bits+7)/8)])
     <CODE ENDS>

     Scalars are assumed to be randomly generated bytes.  For X25519, in
     order to decode 32 random bytes as an integer scalar, set the three
     least significant bits of the first byte and the most significant bit
     of the last to zero, set the second most significant bit of the last
     byte to 1 and, finally, decode as little-endian.  This means that the
     resulting integer is of the form 2^254 plus eight times a value
     between 0 and 2^251 - 1 (inclusive).  Likewise, for X448, set the two
     least significant bits of the first byte to 0, and the most
     significant bit of the last byte to 1.  This means that the resulting
     integer is of the form 2^447 plus four times a value between 0 and
     2^445 - 1 (inclusive).

     <CODE BEGINS>
     def decodeScalar25519(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 248
         k_list[31] &= 127
         k_list[31] |= 64
         return decodeLittleEndian(k_list, 255)

     def decodeScalar448(k):
         k_list = [ord(b) for b in k]
         k_list[0] &= 252
         k_list[55] |= 128
         return decodeLittleEndian(k_list, 448)
     <CODE ENDS>

     To implement the X25519(k, u) and X448(k, u) functions (where k is
     the scalar and u is the u-coordinate), first decode k and u and then
     perform the following procedure, which is taken from [curve25519] and
     based on formulas from [montgomery].  All calculations are performed
     in GF(p), i.e., they are performed modulo p.  The constant a24 is
     (486662 - 2) / 4 = 121665 for curve25519/X25519 and (156326 - 2) / 4
     = 39081 for curve448/X448.

     x_1 = u
     x_2 = 1
     z_2 = 0
     x_3 = u
     z_3 = 1
     swap = 0

     For t = bits-1 down to 0:
         k_t = (k >> t) & 1
         swap ^= k_t
         // Conditional swap; see text below.
         (x_2, x_3) = cswap(swap, x_2, x_3)
         (z_2, z_3) = cswap(swap, z_2, z_3)
         swap = k_t

         A = x_2 + z_2
         AA = A^2
         B = x_2 - z_2
         BB = B^2
         E = AA - BB
         C = x_3 + z_3
         D = x_3 - z_3
         DA = D * A
         CB = C * B
         x_3 = (DA + CB)^2
         z_3 = x_1 * (DA - CB)^2
         x_2 = AA * BB
         z_2 = E * (AA + a24 * E)

     // Conditional swap; see text below.
     (x_2, x_3) = cswap(swap, x_2, x_3)
     (z_2, z_3) = cswap(swap, z_2, z_3)
     Return x_2 * (z_2^(p - 2))

     (Note that these formulas are slightly different from Montgomery's
     original paper.  Implementations are free to use any correct
     formulas.)

     Finally, encode the resulting value as 32 or 56 bytes in little-
     endian order.  For X25519, the unused, most significant bit MUST be
     zero.

     The cswap function SHOULD be implemented in constant time (i.e.,
     independent of the swap argument).  For example, this can be done as
     follows:

     cswap(swap, x_2, x_3):
           dummy = mask(swap) AND (x_2 XOR x_3)
           x_2 = x_2 XOR dummy
           x_3 = x_3 XOR dummy
           Return (x_2, x_3)

     Where mask(swap) is the all-1 or all-0 word of the same length as x_2
     and x_3, computed, e.g., as mask(swap) = 0 - swap.
-/

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
-/

/- RFC text (verbatim):
RFC 7748 5:
  5.  The X25519 and X448 Functions

     The "X25519" and "X448" functions perform scalar multiplication on
     the Montgomery form of the above curves.  (This is used when
     implementing Diffie-Hellman.)  The functions take a scalar and a
     u-coordinate as inputs and produce a u-coordinate as output.
     Although the functions work internally with integers, the inputs and
     outputs are 32-byte strings (for X25519) or 56-byte strings (for
     X448) and this specification defines their encoding.

     The u-coordinates are elements of the underlying field GF(2^255 - 19)
     or GF(2^448 - 2^224 - 1) and are encoded as an array of bytes, u, in
     little-endian order such that u[0] + 256*u[1] + 256^2*u[2] + ... +
     256^(n-1)*u[n-1] is congruent to the value modulo p and u[n-1] is
     minimal.  When receiving such an array, implementations of X25519
     (but not X448) MUST mask the most significant bit in the final byte.
     This is done to preserve compatibility with point formats that
     reserve the sign bit for use in other protocols and to increase
-/

