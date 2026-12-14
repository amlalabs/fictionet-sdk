import Keys.Spec.ProtoSpec.Tail3

section

namespace Keys

open Asn1Spec (Node Rules NodeEncodes Oid OidNode NullNode UIntNode IntNode OctetStr BitStr SetOfOrder CharacterContent DefaultComp bigEndian)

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
/-- MAY rejections a generator is free to trigger: an algorithm outside the
scope, a named curve outside the scope (RFC 5480 2.1.1 allows any
namedCurve), the compressed point form (RFC 5480 2.2 allows it), and an inner
ECPrivateKey in BER that is not DER (RFC 5915 Section 4 makes DER a SHOULD;
`.tlv` and `.asn1` are MAY codes only through that rule). All others mark
output the RFCs forbid: a missing ECPrivateKey parameters field (RFC 5915
Section 3, MUST include), an invalid key or mismatched public key (the
fields' meanings, RFC 8017 A.1.2, RFC 5915 Section 3, RFC 5958 Section 2),
a version this document does not define, undefined components, and an
RSASSA-PSS hash or mask generation function outside the sets this version
of RFC 8017 lists (A.2.1, A.2.3: "SHALL be"). -/
def generatorMayTrigger : Error → Prop
  | .unsupportedAlgorithm => True
  | .unsupportedCurve => True
  | .unsupportedPointFormat => True
  | .tlv => True
  | .asn1 => True
  | _ => False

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
/-- A generator writing value `v` as `b` under rules `r` conforms: `b`
denotes `v`, breaks no MUST rule, fails no check except those listed in
`generatorMayTrigger`, and meets the generator-only encoding rules
(including RFC 7748 Section 5 canonical output). -/
def Format.Generated {V : Type} (F : Format V) (r : Rules) (v : V) (b : Bytes) : Prop :=
  F.denotes r b v ∧ (∀ e, ¬ F.must r b e) ∧ (∀ e, F.may r b e → generatorMayTrigger e) ∧
    F.generatorRules r b v

/-! ### The formats -/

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

RFC 5208 5:
  5.  Private-Key Information Syntax

     This section gives the syntax for private-key information.

     Private-key information shall have ASN.1 type PrivateKeyInfo:

        PrivateKeyInfo ::= SEQUENCE {
          version                   Version,
          privateKeyAlgorithm       PrivateKeyAlgorithmIdentifier,
          privateKey                PrivateKey,
          attributes           [0]  IMPLICIT Attributes OPTIONAL }

        Version ::= INTEGER

        PrivateKeyAlgorithmIdentifier ::= AlgorithmIdentifier

        PrivateKey ::= OCTET STRING

        Attributes ::= SET OF Attribute

     The fields of type PrivateKeyInfo have the following meanings:

        version is the syntax version number, for compatibility with
        future revisions of this document.  It shall be 0 for this version
        of the document.

        privateKeyAlgorithm identifies the private-key algorithm.  One
        example of a private-key algorithm is PKCS #1's rsaEncryption
        [PKCS#1].

        privateKey is an octet string whose contents are the value of the
        private key.  The interpretation of the contents is defined in the
        registration of the private-key algorithm.  For an RSA private
        key, for example, the contents are a BER encoding of a value of
        type RSAPrivateKey.

        attributes is a set of attributes.  These are the extended
        information that is encrypted along with the private-key
        information.
-/
/-- OneAsymmetricKey / PrivateKeyInfo (RFC 5958 Section 2, RFC 5208
Section 5). -/
def oneAsymmetricKey (km : KeyMath) (reg : Charsets.Iso2022.Register) :
    Format OneAsymmetricKey where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ OakTlv r reg t v.raw ∧ MaterialOf r v.raw v.material
  must r b e := LayerMust r (OakTlv r reg) (OakMust r) b e
  may r b e := LayerMay r (OakTlv r reg) (OakMay km r) b e
  equiv := OneAsymmetricKey.Equiv
  generatorRules _ _ v := OakGeneratorRules v.raw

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
/-- AsymmetricKeyPackage (RFC 5958 Section 2). -/
def asymmetricKeyPackage (km : KeyMath) (reg : Charsets.Iso2022.Register) :
    Format (List OneAsymmetricKey) where
  denotes r b vs := ∃ t ts, NodeEncodes r t b ∧ t = .cons ⟨.universal, 16⟩ ts ∧
    List.Forall₂ (fun x v => OakTlv r reg x v.raw ∧ MaterialOf r v.raw v.material) ts vs
  must r b e := LayerMust r (PackageTlv r reg)
    (fun ks e => (e = .emptyPackage ∧ ks = []) ∨ ∃ k ∈ ks, OakMust r k e) b e
  may r b e := LayerMay r (PackageTlv r reg) (fun ks e => ∃ k ∈ ks, OakMay km r k e) b e
  equiv := List.Forall₂ OneAsymmetricKey.Equiv
  generatorRules _ _ vs := ∀ v ∈ vs, OakGeneratorRules v.raw


end Keys

end
