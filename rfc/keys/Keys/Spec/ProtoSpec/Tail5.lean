import Keys.Spec.ProtoSpec.Tail4

section

namespace Keys

open Asn1Spec (Node Rules NodeEncodes Oid OidNode NullNode UIntNode IntNode OctetStr BitStr SetOfOrder CharacterContent DefaultComp bigEndian)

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
-/
/-- EncryptedPrivateKeyInfo (RFC 5958 Section 3, RFC 5208 Section 6). The
encryption algorithm set is open (KeyEncryptionAlgorithms, "Extensible");
these RFCs put no rule on the outer value beyond its syntax. -/
def encryptedPrivateKeyInfo (reg : Charsets.Iso2022.Register) :
    Format EncryptedPrivateKeyInfo where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ EpkiTlv r reg t v
  must r b e := LayerMust r (EpkiTlv r reg) (fun _ _ => False) b e
  may _ _ _ := False
  equiv := (· = ·)

/- States no RFC rule: a key-encryption algorithm's decryption, a parameter; the algorithms are outside these RFCs. -/
/-- A key-encryption algorithm's decryption (RFC 8018 and others; outside
these RFCs). -/
structure Decryption where
  decrypt : AlgId → Bytes → Option Bytes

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
/-- RFC 5958 Section 3: encryptedData is the encryption of the encoded
PrivateKeyInfo; "receivers MUST support BER", so the plaintext is read as BER
(which includes DER). -/
def EncryptedHolds (km : KeyMath) (reg : Charsets.Iso2022.Register) (dec : Decryption)
    (v : EncryptedPrivateKeyInfo) (k : OneAsymmetricKey) : Prop :=
  ∃ pt, dec.decrypt v.encryptionAlgorithm v.encryptedData = some pt ∧
    (oneAsymmetricKey km reg).Acceptable .ber pt k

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
/-- RFC 5958 Section 3, steps 1 and 2: a generator encrypts a conforming
PrivateKeyInfo encoding. Syntactic plaintext acceptance alone would allow
invalid key values that a permissive decoder is allowed to return. The
decryption operation belongs to the selected encryption algorithm. -/
def EncryptedGenerated (km : KeyMath) (reg : Charsets.Iso2022.Register) (dec : Decryption)
    (v : EncryptedPrivateKeyInfo) (k : OneAsymmetricKey) (r : Rules) (b : Bytes) : Prop :=
  (encryptedPrivateKeyInfo reg).Generated r v b ∧
  ∃ pt, dec.decrypt v.encryptionAlgorithm v.encryptedData = some pt ∧
    (oneAsymmetricKey km reg).Generated .ber k pt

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
/-- ECPrivateKey on its own (RFC 5915 Sections 3 and 4) with its curve:
`none` when the key names a curve outside the scope (accepted without
interpreting the key, see the header). -/
structure EcKeyValue where
  key : EcPrivateKey
  curve : Option Curve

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
def ecPrivateKey (km : KeyMath) : Format EcKeyValue where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ EcPrivateKeyTlv r t v.key ∧
    ecKeyCurve .standalone v.key = v.curve
  must r b e := LayerMust r (EcPrivateKeyTlv r) (EcKeyMust .standalone) b e
  may r b e := LayerMay r (EcPrivateKeyTlv r) (EcKeyMay km .standalone) b e
  equiv a b := a.key = b.key ∧ a.curve = b.curve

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
/-- RSAPrivateKey on its own (RFC 8017 A.1.2). -/
def rsaPrivateKey : Format RsaPrivateKey where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ RsaPrivateKeyTlv t v
  must r b e := LayerMust r RsaPrivateKeyTlv RsaKeyMust b e
  may r b e := LayerMay r RsaPrivateKeyTlv RsaKeyMay b e
  equiv := (· = ·)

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
/-- RSAPublicKey on its own (RFC 8017 A.1.1); a decoder may check it against
Section 3.1. -/
def rsaPublicKey : Format RsaPublicKey where
  denotes r b v := ∃ t, NodeEncodes r t b ∧ RsaPublicKeyTlv t v
  must r b e := LayerMust r RsaPublicKeyTlv (fun _ _ => False) b e
  may r b e := LayerMay r RsaPublicKeyTlv (fun k e => e = .invalidKey ∧ ¬ k.MathValid) b e
  equiv := (· = ·)

/-! ### Generator rules beyond validity -/

/- RFC text (verbatim):
RFC 5958 7.1:
  7.1.  Registration of media subtype application/pkcs8

     Type name: application

     Subtype name: pkcs8

     Required parameters: None

     Optional parameters: None

     Encoding considerations: binary

     Security considerations: Carries a cryptographic private key.
                              See section 6.

     Interoperability considerations:

           The PKCS #8 object inside this media type MUST be DER-encoded
           PrivateKeyInfo.

     Published specification: RFC 5958

     Applications which use this media type:

       Any MIME-compliant transport that processes asymmetric keys.

     Additional information:

       Magic number(s): None
       File extension(s): .p8
       Macintosh File Type Code(s):

     Person & email address to contact for further information:

       Sean Turner <turners@ieca.com>

     Restrictions on usage: none

     Author:

       Sean Turner <turners@ieca.com>

     Intended usage: COMMON

     Change controller:

       The IESG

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
/-- RFC 5958 Section 7.1: "The PKCS #8 object inside this media type MUST be
DER-encoded PrivateKeyInfo." The DER covers the PrivateKeyInfo encoding, not
the octets inside its privateKey and publicKey strings (RFC 5208 Section 5:
the RSA contents "are a BER encoding"). -/
def Pkcs8MediaType (km : KeyMath) (reg : Charsets.Iso2022.Register) (v : OneAsymmetricKey)
    (b : Bytes) : Prop :=
  (oneAsymmetricKey km reg).Generated .der v b

/- RFC text (verbatim):
RFC 8017 Appendix C:
     -- When id-sha1, id-sha224, id-sha256, id-sha384, id-sha512,
     -- id-sha512-224, and id-sha512-256 are used in an
     -- AlgorithmIdentifier, the parameters (which are optional) SHOULD be
     -- omitted, but if present, they SHALL have a value of type NULL.
     -- However, implementations MUST accept AlgorithmIdentifier values
     -- both without parameters and with NULL parameters.

     -- Exception: When formatting the DigestInfoValue in EMSA-PKCS1-v1_5
     -- (see Section 9.2), the parameters field associated with id-sha1,
     -- id-sha224, id-sha256, id-sha384, id-sha512, id-sha512-224, and
-/
/-- RFC 8017 Appendix C, an ASN.1 comment: "When id-sha1, id-sha224,
id-sha256, id-sha384, id-sha512,
-- id-sha512-224, and id-sha512-256 are used in an
-- AlgorithmIdentifier, the parameters (which are optional) SHOULD be
-- omitted". RFC 8017 B.1: "should generally be omitted". -/
def HashParamsRecommended (h : AlgId) : Prop := digestOf h ≠ none → h.parameters = none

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
/-- RFC 8017 B.1 and RFC 6234: digest output lengths in octets. -/
def Digest.outputLength : Digest → Nat
  | .sha1 => 20
  | .sha224 | .sha512_224 => 28
  | .sha256 | .sha512_256 => 32
  | .sha384 => 48
  | .sha512 => 64


end Keys

end
