module

public import Std
public import AAuth.Identifiers

@[expose] public section

namespace AAuth

/- States no RFC rule: an interned parsed identifier; Interface.text gives its exact characters. -/
/-- Interned parsed identifiers. Equality is identity within the indicated field's namespace. -/
abbrev Name := UInt64
/- States no RFC rule: seconds since the epoch, as JWT NumericDate values carry them. -/
abbrev Time := UInt64

/- States no RFC rule: the exact characters of a wire value. -/
/-- The exact characters of a wire value. -/
abbrev Text := Identifiers.Text

/- States no RFC rule: the opaque wire types the model is parametric in (JSON, bytes, scopes, signatures). -/
structure Formats where
  Json : Type
  /-- An envelope representation that preserves exact signed JWT identity. -/
  Jose : Type
  Signature : Type
  Bytes : Type
  Scope : Type

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.

draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
inductive Algorithm where
  | ed25519 | es256 | other (registered : Name) | prohibited
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.

draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
/-- The identifiers §§11.3.1 and 11.5.1 name as never usable: "none", the
    polymorphic "EdDSA", and the symmetric "HS256", "HS384" and "HS512". -/
def refusedAlgorithmNames : List Text :=
  [['n', 'o', 'n', 'e'], ['E', 'd', 'D', 'S', 'A'], ['H', 'S', '2', '5', '6'],
    ['H', 'S', '3', '8', '4'], ['H', 'S', '5', '1', '2']]

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.

draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
/-- §11.3.1 Algorithm Determination, from the `alg` member as written.
    "The alg member MUST be present and MUST be a fully-specified identifier
    ... A verifier MUST reject a key whose alg is absent." "The polymorphic
    EdDSA identifier MUST NOT be used." "none, any algorithm whose JOSE
    Implementation Requirement is Prohibited, and symmetric algorithms (the
    oct key type and the HS256, HS384, and HS512 identifiers) MUST NOT be
    used." `joseProhibited` reads the JOSE Implementation Requirements column
    of the IANA "JSON Web Signature and Encryption Algorithms" registry and
    `registered` interns any other registered identifier. -/
def Algorithm.ofJose (joseProhibited : Text → Bool) (registered : Text → Name) :
    Option Text → Algorithm
  | none => .prohibited
  | some name =>
    if name = ['E', 'd', '2', '5', '5', '1', '9'] then .ed25519
    else if name = ['E', 'S', '2', '5', '6'] then .es256
    else if name ∈ refusedAlgorithmNames ∨ joseProhibited name = true then .prohibited
    else .other (registered name)

/- RFC text (verbatim):
RFC 7517 4.1:
  4.1.  "kty" (Key Type) Parameter

     The "kty" (key type) parameter identifies the cryptographic algorithm
     family used with the key, such as "RSA" or "EC".  "kty" values should
     either be registered in the IANA "JSON Web Key Types" registry
     established by [JWA] or be a value that contains a Collision-
     Resistant Name.  The "kty" value is a case-sensitive string.  This
     member MUST be present in a JWK.

     A list of defined "kty" values can be found in the IANA "JSON Web Key
     Types" registry established by [JWA]; the initial contents of this
     registry are the values defined in Section 6.1 of [JWA].

     The key type definitions include specification of the members to be
     used for those key types.  Members used with specific "kty" values
     can be found in the IANA "JSON Web Key Parameters" registry
     established by Section 8.1.

RFC 7517 4.4:
  4.4.  "alg" (Algorithm) Parameter

     The "alg" (algorithm) parameter identifies the algorithm intended for
     use with the key.  The values used should either be registered in the
     IANA "JSON Web Signature and Encryption Algorithms" registry
     established by [JWA] or be a value that contains a Collision-
     Resistant Name.  The "alg" value is a case-sensitive ASCII string.
     Use of this member is OPTIONAL.

RFC 7518 6.2.1.1:
  6.2.1.1.  "crv" (Curve) Parameter

     The "crv" (curve) parameter identifies the cryptographic curve used
     with the key.  Curve values from [DSS] used by this specification
     are:

     o  "P-256"
     o  "P-384"
     o  "P-521"

     These values are registered in the IANA "JSON Web Key Elliptic Curve"
     registry defined in Section 7.6.  Additional "crv" values can be
     registered by other specifications.  Specifications registering
     additional curves must define what parameters are used to represent
     keys for the curves registered.  The "crv" value is a case-sensitive
     string.

     SEC1 [SEC1] point compression is not supported for any of these three
     curves.

RFC 8037 2:
  2.  Key Type "OKP"

     A new key type (kty) value "OKP" (Octet Key Pair) is defined for
     public key algorithms that use octet strings as private and public
     keys.  It has the following parameters:

     o  The parameter "kty" MUST be "OKP".

     o  The parameter "crv" MUST be present and contain the subtype of the
        key (from the "JSON Web Elliptic Curve" registry).

     o  The parameter "x" MUST be present and contain the public key
        encoded using the base64url [RFC4648] encoding.

     o  The parameter "d" MUST be present for private keys and contain the
        private key encoded using the base64url encoding.  This parameter
        MUST NOT be present for public keys.

     Note: Do not assume that there is an underlying elliptic curve,
     despite the existence of the "crv" and "x" parameters.  (For
     instance, this key type could be extended to represent Diffie-Hellman
     (DH) algorithms based on hyperelliptic surfaces.)

     When calculating JWK Thumbprints [RFC7638], the three public key
     fields are included in the hash input in lexicographic order: "crv",
     "kty", and "x".
-/
/-- The members of a JWK that decide its algorithm (RFC 7517 §§4.1 and 4.4,
    RFC 7518 §6.2.1.1, RFC 8037 §2). -/
structure Jwk where
  alg : Option Text
  kty : Text
  crv : Option Text
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.

RFC 8037 2:
  2.  Key Type "OKP"

     A new key type (kty) value "OKP" (Octet Key Pair) is defined for
     public key algorithms that use octet strings as private and public
     keys.  It has the following parameters:

     o  The parameter "kty" MUST be "OKP".

     o  The parameter "crv" MUST be present and contain the subtype of the
        key (from the "JSON Web Elliptic Curve" registry).

     o  The parameter "x" MUST be present and contain the public key
        encoded using the base64url [RFC4648] encoding.

     o  The parameter "d" MUST be present for private keys and contain the
        private key encoded using the base64url encoding.  This parameter
        MUST NOT be present for public keys.

     Note: Do not assume that there is an underlying elliptic curve,
     despite the existence of the "crv" and "x" parameters.  (For
     instance, this key type could be extended to represent Diffie-Hellman
     (DH) algorithms based on hyperelliptic surfaces.)

     When calculating JWK Thumbprints [RFC7638], the three public key
     fields are included in the hash input in lexicographic order: "crv",
     "kty", and "x".

RFC 9864 2.2:
  2.2.  Edwards-curve Digital Signature Algorithm (EdDSA)

     [RFC8037] defines a way to use EdDSA with JOSE, and [RFC9053] defines
     a way to use it with COSE.  Both register polymorphic EdDSA algorithm
     identifiers.

     The following fully-specified JOSE and COSE EdDSA algorithms are
     defined by this specification:

      +=========+=======+================+================+=============+
      | Name    | COSE  | Description    | JOSE           | COSE        |
      |         | Value |                | Implementation | Recommended |
      |         |       |                | Requirements   |             |
      +=========+=======+================+================+=============+
      | Ed25519 | -19   | EdDSA using    | Optional       | Yes         |
      |         |       | the Ed25519    |                |             |
      |         |       | parameter set  |                |             |
      |         |       | in Section 5.1 |                |             |
      |         |       | of [RFC8032]   |                |             |
      +---------+-------+----------------+----------------+-------------+
      | Ed448   | -53   | EdDSA using    | Optional       | Yes         |
      |         |       | the Ed448      |                |             |
      |         |       | parameter set  |                |             |
      |         |       | in Section 5.2 |                |             |
      |         |       | of [RFC8032]   |                |             |
      +---------+-------+----------------+----------------+-------------+

                        Table 2: EdDSA Algorithm Values

RFC 7518 3.4:
  3.4.  Digital Signature with ECDSA

     The Elliptic Curve Digital Signature Algorithm (ECDSA) [DSS] provides
     for the use of Elliptic Curve Cryptography, which is able to provide
     equivalent security to RSA cryptography but using shorter key sizes
     and with greater processing speed for many operations.  This means
     that ECDSA digital signatures will be substantially smaller in terms
     of length than equivalently strong RSA digital signatures.

     This specification defines the use of ECDSA with the P-256 curve and
     the SHA-256 cryptographic hash function, ECDSA with the P-384 curve
     and the SHA-384 hash function, and ECDSA with the P-521 curve and the
     SHA-512 hash function.  The P-256, P-384, and P-521 curves are
     defined in [DSS].

     The ECDSA P-256 SHA-256 digital signature is generated as follows:

     1.  Generate a digital signature of the JWS Signing Input using ECDSA
         P-256 SHA-256 with the desired private key.  The output will be
         the pair (R, S), where R and S are 256-bit unsigned integers.

     2.  Turn R and S into octet sequences in big-endian order, with each
         array being be 32 octets long.  The octet sequence
         representations MUST NOT be shortened to omit any leading zero
         octets contained in the values.

     3.  Concatenate the two octet sequences in the order R and then S.
         (Note that many ECDSA implementations will directly produce this
         concatenation as their output.)

     4.  The resulting 64-octet sequence is the JWS Signature value.

     The following "alg" (algorithm) Header Parameter values are used to
     indicate that the JWS Signature is a digital signature value computed
     using the corresponding algorithm:

             +-------------------+-------------------------------+
             | "alg" Param Value | Digital Signature Algorithm   |
             +-------------------+-------------------------------+
             | ES256             | ECDSA using P-256 and SHA-256 |
             | ES384             | ECDSA using P-384 and SHA-384 |
             | ES512             | ECDSA using P-521 and SHA-512 |
             +-------------------+-------------------------------+

     The ECDSA P-256 SHA-256 digital signature for a JWS is validated as
     follows:

     1.  The JWS Signature value MUST be a 64-octet sequence.  If it is
         not a 64-octet sequence, the validation has failed.

     2.  Split the 64-octet sequence into two 32-octet sequences.  The
         first octet sequence represents R and the second S.  The values R
         and S are represented as octet sequences using the Integer-to-
         OctetString Conversion defined in Section 2.3.7 of SEC1 [SEC1]
         (in big-endian octet order).

     3.  Submit the JWS Signing Input, R, S, and the public key (x, y) to
         the ECDSA P-256 SHA-256 validator.

     Signing and validation with the ECDSA P-384 SHA-384 and ECDSA P-521
     SHA-512 algorithms is performed identically to the procedure for
     ECDSA P-256 SHA-256 -- just using the corresponding hash algorithms
     with correspondingly larger result values.  For ECDSA P-384 SHA-384,
     R and S will be 384 bits each, resulting in a 96-octet sequence.  For
     ECDSA P-521 SHA-512, R and S will be 521 bits each, resulting in a
     132-octet sequence.  (Note that the Integer-to-OctetString Conversion
     defined in Section 2.3.7 of SEC1 [SEC1] used to represent R and S as
     octet sequences adds zero-valued high-order padding bits when needed
     to round the size up to a multiple of 8 bits; thus, each 521-bit
     integer is represented using 528 bits in 66 octets.)

     Examples using these algorithms are shown in Appendices A.3 and A.4
     of [JWS].
-/
/-- draft-hardt-oauth-aauth-protocol-11 §11.3.1: "A verifier MUST reject a
    key whose kty or, where present, crv disagrees with its alg". Ed25519 is an OKP key on curve Ed25519 (RFC 8037
    §3.1, RFC 9864 §2.2) and ES256 an EC key on P-256 (RFC 7518 §3.4). The
    symmetric key type `oct` agrees with no usable algorithm. For another
    registered algorithm `otherAgrees` gives its registration's key type. -/
def Jwk.agrees (otherAgrees : Jwk → Bool) (key : Jwk) : Bool :=
  if key.alg = some ['E', 'd', '2', '5', '5', '1', '9'] then
    key.kty = ['O', 'K', 'P'] ∧ (key.crv = none ∨ key.crv = some ['E', 'd', '2', '5', '5', '1', '9'])
  else if key.alg = some ['E', 'S', '2', '5', '6'] then
    key.kty = ['E', 'C'] ∧ (key.crv = none ∨ key.crv = some ['P', '-', '2', '5', '6'])
  else key.kty ≠ ['o', 'c', 't'] ∧ otherAgrees key = true

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2:
  11.2.  Metadata Documents

     Participants publish metadata at well-known URLs ([RFC8615]).

     When fetching a metadata document, implementations MUST verify that
     it contains an issuer member, and that the issuer value matches the
     URL the document was retrieved from (the URL minus the /.well-
     known/{dwk} suffix), compared by byte equality.  A document with no
     issuer MUST be rejected with issuer_missing; one whose issuer does
     not match MUST be rejected with issuer_mismatch
     ([I-D.hardt-httpbis-signature-key]).  This is the check [RFC8414],
     Section 3.3 requires of authorization server metadata, and it
     prevents a document hosted at one domain from claiming the issuer of
     another.

     The following fields are defined identically across all four metadata
     documents (aauth-agent.json, aauth-resource.json, aauth-person.json,
     aauth-access.json):

     +=====================+===========+====================================+
     |Field                |Requirement|Description                         |
     +=====================+===========+====================================+
     |issuer               |REQUIRED   |The server's HTTPS URL.  MUST match |

draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
inductive Metadata where
  | agent | person | resource | access
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5:
  11.5.  AAuth Tokens

     Agent tokens Section 5.3, person tokens Section 7.1.1, resource
     tokens Section 6, and auth tokens Section 9.4 are JWTs ([RFC7519])
     that share the header and claims below.  Each token's own section
     states the values these take for it and the claims specific to it.

draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
inductive TokenKind where
  | agent | person | resource | auth
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.2:
  11.3.2.  Keying Material

     The signing key is conveyed in the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]).  Agents MUST use the jwt scheme,
     presenting a token that carries their public key in cnf; agents MUST
     NOT use the jwks_uri or hwk scheme for AAuth resource, PS, or AS
     requests.  Which token the agent presents depends on what the
     recipient needs to know.  All three carry the same key in cnf, so

     signature verification is identical.

       +==============+==================================+============+
       | Token        | Presented to                     | Asserts    |
       +==============+==================================+============+
       | Agent token  | the PS and the AP always; a      | which      |
       | Section 5.3  | resource for agent identity and  | agent      |
       |              | resource-managed access          |            |
       +--------------+----------------------------------+------------+
       | Person token | a resource, at its authorization | which      |
       | Section      | endpoint or where it requires    | person     |
       | 7.1.1        | the person's identity            |            |
       +--------------+----------------------------------+------------+
       | Auth token   | a resource, once it has          | what is    |
       | Section 9.4  | authorized the agent             | authorized |
       +--------------+----------------------------------+------------+

                                   Table 13

     A PS, AS, AP, or resource making a signed AAuth request in its own
     right, such as a PS-to-AS token request Section 9.1.1 or a revocation
     Section 11.12, MUST use the jwks_uri scheme.  The id parameter MUST
     be the server's issuer as published in its metadata Section 11.2, and
     dwk MUST be that metadata document's well-known name: aauth-
     person.json, aauth-access.json, aauth-agent.json, or aauth-
     resource.json.

     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     The recipient resolves id to the caller's identity, which is the iss
     of every token that server mints.  A resource that acts as an agent
     to reach a downstream resource Section 10.1 signs as an agent: it
     presents its own agent token under the jwt scheme.

     AAuth does not use the hwk scheme; the agent token is the minimum
     AAuth credential.  The jkt-jwt scheme is used only in the agent
     provider's key-refresh ceremony ([I-D.hardt-aauth-bootstrap]).

draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.
-/
structure Key where
  id : Name
  algorithm : Algorithm
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.

draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.
-/
structure Common where
  typ : TokenKind
  dwk : Metadata
  alg : Algorithm
  kid : Name
  iss : Name
  jti : Name
  iat : Time
  exp : Time
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.2:
  7.1.2.  Person Token Structure

     A person token is a JWT with typ: aa-person+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: PS URL
     *  dwk: aauth-person.json
     *  cnf: jwk is the agent's public key
     *  exp: Person tokens MUST NOT have a lifetime exceeding 1 hour, and
        MUST NOT outlive the agent token presented when the token was
        requested, the upstream_token when the request carried one
        Section 10.1.1, or, when mission_s256 is present, the mission's
        expires_at Section 8.2.

     Required payload claims specific to person tokens:

     *  aud: The URL of the resource this token identifies the person to
     *  sub: Directed user identifier, with the same value the PS uses in
        the sub claim of auth tokens it issues for this aud Section 9.4.1

     Optional payload claims:

     *  mission_s256: The mission the agent is operating under Section 8,
        when the request named one.  The base64url-encoded SHA-256 hash of
        the approved mission JSON, without padding.
     *  tenant: Tenant identifier per OpenID Connect Enterprise Extensions
        1.0 [OpenID.Enterprise], declaring the organization the person
        belongs to.  It lets a resource apply organizational policy before
        it issues anything Section 13.10.  It is not part of the
        identifier; see Section 14.1.

     {
       "typ": "aa-person+jwt",
       "alg": "Ed25519",
       "kid": "ps-key-1"
     }

     {
       "iss": "https://ps.example",
       "dwk": "aauth-person.json",
       "aud": "https://resource.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "jti": "pt-3ab910",
       "iat": 1730217600,
       "exp": 1730221200
     }

     A person token MUST NOT contain scope or account.

draft-hardt-oauth-aauth-protocol-11 14.1:
  14.1.  Directed Identifiers

     The PS SHOULD provide a pairwise pseudonymous user identifier (sub)
     per resource, preventing resources from correlating users across
     trust domains.  Each resource sees a different sub for the same user,
     preserving user privacy.

     A sub MUST be unique within the issuer, so (iss, sub) identifies the
     person unambiguously and tenant is never part of the identifier.  The
     same value MUST be used in the person token Section 7.1.2, in the
     resource token the resource derives from it, and in every auth token
     issued for that resource, and MUST NOT vary with the agent or its
     key.

     Directed identifiers limit correlation between resources.  They do
     not make a person's activity at one resource unlinkable across their
     agents: the agent signs with one key everywhere and that key appears
     in cnf in every token, so parties able to compare thumbprints
     correlate regardless of sub.

     The person token reduces what a resource learns before authorization
     rather than increasing it.  Presenting an agent token discloses the
     agent provider's domain and an agent identifier that is the same at
     every resource the agent visits — and because each agent belongs to
     exactly one person Section 13.14, that identifier is a globally
     correlatable pseudonym for the person.  A person token replaces both
     with an identifier scoped to the one resource receiving it.
-/
structure Identity where
  ps : Name
  sub : Name
  mission : Option Name := none
  tenant : Option Name := none
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 4.2.4:
  4.2.4.  PS Authorization Access (Three-Party)

     The resource has no access server.  It accepts identity and consent
     asserted by whichever PS issued the person token it verified, and
     applies its own policy to the claims in the auth token the PS returns
     Section 13.7.  Any PS can assert to any resource without bilateral
     setup.

     Agent                                 Resource       PS
       |                                      |            |
       | HTTP Sig w/ person_token             |            |
       | POST authorization_endpoint          |            |
       |------------------------------------->|            |
       |                                      |            |
       | resource_token (aud = PS URL)        |            |
       |<-------------------------------------|            |
       |                                      |            |
       | HTTP Sig w/ agent_token              |            |
       | POST auth_token_endpoint             |            |
       | w/ resource_token                    |            |
       | + presented_token                    |            |
       |-------------------------------------------------->|
       |                                      |            |
       | auth_token                           |            |
       |<--------------------------------------------------|
       |                                      |            |
       | HTTP Sig w/ auth_token               |            |
       | GET /api/documents                   |            |
       |------------------------------------->|            |
       |                                      |            |
       | 200 OK                               |            |
       |<-------------------------------------|            |

                Figure 5: PS Authorization Access (Three-Party)

     1.  Presenting its person token, the agent requests access at the
         resource's authorization endpoint, or calls the resource and
         receives a 401 challenge carrying a resource token Section 6.
     2.  The agent sends the resource token to its PS, which returns an
         auth token Section 7.2.
     3.  The agent presents the auth token to the resource.

draft-hardt-oauth-aauth-protocol-11 7.1.4:
  7.1.4.  Person Token Verification

     Verify the person token per Section 11.5.2, with typ aa-person+jwt
     and dwk aauth-person.json, then:

     1.  Verify aud matches the resource's own identifier.

     2.  cnf.jwk is REQUIRED.  Verify it matches the key used to sign the
         HTTP request, applying the same structural checks as auth token
         verification Section 9.4.3.2.

     A recipient MUST reject an aa-person+jwt wherever an auth token is
     required.  Only typ distinguishes the two Section 13.11.

     sub is unique within the issuer, not globally.  A resource MUST treat
     (iss, sub) as the identifier, MUST treat the value as opaque, and
     MUST NOT match a sub received from one issuer against a record
     established under another, however the values compare.
-/
structure Subject where
  issuer : Name
  sub : Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.4:
  7.1.4.  Person Token Verification

     Verify the person token per Section 11.5.2, with typ aa-person+jwt
     and dwk aauth-person.json, then:

     1.  Verify aud matches the resource's own identifier.

     2.  cnf.jwk is REQUIRED.  Verify it matches the key used to sign the
         HTTP request, applying the same structural checks as auth token
         verification Section 9.4.3.2.

     A recipient MUST reject an aa-person+jwt wherever an auth token is
     required.  Only typ distinguishes the two Section 13.11.

     sub is unique within the issuer, not globally.  A resource MUST treat
     (iss, sub) as the identifier, MUST treat the value as opaque, and
     MUST NOT match a sub received from one issuer against a record
     established under another, however the values compare.
-/
def Identity.subject (identity : Identity) : Subject := ⟨identity.ps, identity.sub⟩

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12:
  11.12.  Token Revocation

     A PS and an AS SHOULD provide a revocation endpoint, and so SHOULD a
     resource that accepts person tokens.  A resource that accepts only
     agent tokens receives no revocations.  Revocation endpoints are
     advertised in server metadata as revocation_endpoint.  A server
     without one honors a revoked token until its exp.

draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
structure TokenRef where
  issuer : Name
  jti : Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
def Common.ref (c : Common) : TokenRef := ⟨c.iss, c.jti⟩

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.2:
  7.1.2.  Person Token Structure

     A person token is a JWT with typ: aa-person+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: PS URL
     *  dwk: aauth-person.json
     *  cnf: jwk is the agent's public key
     *  exp: Person tokens MUST NOT have a lifetime exceeding 1 hour, and
        MUST NOT outlive the agent token presented when the token was
        requested, the upstream_token when the request carried one
        Section 10.1.1, or, when mission_s256 is present, the mission's
        expires_at Section 8.2.

     Required payload claims specific to person tokens:

     *  aud: The URL of the resource this token identifies the person to
     *  sub: Directed user identifier, with the same value the PS uses in
        the sub claim of auth tokens it issues for this aud Section 9.4.1

     Optional payload claims:

     *  mission_s256: The mission the agent is operating under Section 8,
        when the request named one.  The base64url-encoded SHA-256 hash of
        the approved mission JSON, without padding.
     *  tenant: Tenant identifier per OpenID Connect Enterprise Extensions
        1.0 [OpenID.Enterprise], declaring the organization the person
        belongs to.  It lets a resource apply organizational policy before
        it issues anything Section 13.10.  It is not part of the
        identifier; see Section 14.1.

     {
       "typ": "aa-person+jwt",
       "alg": "Ed25519",
       "kid": "ps-key-1"
     }

     {
       "iss": "https://ps.example",
       "dwk": "aauth-person.json",
       "aud": "https://resource.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "jti": "pt-3ab910",
       "iat": 1730217600,
       "exp": 1730221200
     }

     A person token MUST NOT contain scope or account.

draft-hardt-oauth-aauth-protocol-11 9.4.1:
  9.4.1.  Auth Token Structure

     An auth token is a JWT with typ: aa-auth+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: The URL of the server that issued the auth token — an AS
        (four-party) or a PS (three-party)
     *  dwk: aauth-access.json when issued by an AS, aauth-person.json
        when issued by a PS
     *  cnf: jwk is the agent's public key
     *  exp: Auth tokens MUST NOT have a lifetime exceeding 1 hour, MUST
        NOT expire later than the agent token used to obtain them
        Section 7.9, and MUST NOT expire later than the presented_token of
        the token request Section 7.2 and Section 9.1.1 — a person token,
        which the PS capped at the mission's expires_at when mission_s256
        is present Section 7.1.2, or an auth token bounded the same way in
        its turn.  When the token request carried upstream_token
        Section 10.1.1, the auth token MUST NOT expire later than that
        token either.  A PS-issued auth token carrying mission_s256 MUST
        NOT expire later than the mission's expires_at Section 8.2.

     Required payload claims specific to auth tokens: - aud: The URL of
     the resource the agent is authorized to access. - ps: The person
     server the person is represented by.  Equal to iss when a PS issued
     the token.  An intermediary acting as an agent routes its downstream
     token request here Section 10.1.1. - sub: Directed user identifier,
     copied from the resource token.  An opaque string, unique within iss,
     that identifies the person.  The PS SHOULD derive a pairwise
     pseudonymous value per resource (aud), so different resources see
     different values for the same person Section 14.1.  An auth token
     carries no agent identifier and no delegation chain. cnf binds it to
     one key, and the resource enforces against sub and scope.

     Optional payload claims: - scope: Authorized scopes, as a space-
     separated string of scope values consistent with [RFC9068]
     Section 2.2.3 - account: The account the authorization is for, copied
     from the resource token Section 11.11. - mission_s256: Copied from
     the resource token when it carried one.  Present when the auth token
     was issued in the context of a mission. - tenant: Tenant identifier
     per OpenID Connect Enterprise Extensions 1.0 [OpenID.Enterprise],
     declaring the organization the person belongs to. (iss, tenant)
     identifies the organization.  It is not part of the person's
     identifier, which is (iss, sub).

     The auth token MAY include additional claims registered in the IANA
     JSON Web Token Claims Registry [RFC7519] or defined in OpenID Connect
     Core 1.0 [OpenID.Core] Section 5.1.
-/
structure Bound where
  aud : Name
  key : Key
  identity : Identity
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.2:
  7.2.  Content Addressing

     The R3 hash (r3_s256) is computed as the SHA-256 hash of the bytes of
     the R3 document as served by the resource, base64url-encoded without
     padding.

     The resource's serialization is the document.  There is no
     canonicalization step — verifiers hash the bytes received over the
     wire, not a normalized form.  Resources MUST serialize the R3
     document once and serve those exact bytes verbatim on every request
     for the same r3_uri.  Re-serialization between hash computation and
     serving (e.g. middleware that parses and re-stringifies JSON, CDN
     minification, response framework helpers that reorder keys) will
     produce different bytes and break hash verification.  Resources that
     build R3 documents on the fly SHOULD persist the serialized bytes
     (e.g. in a key-value store keyed by r3_uri or r3_s256) rather than
     re-build the document per request.

     The r3_s256 hash is the document's identity, not the URI.  The AS
     caches documents by hash.  If a resource updates the document at the
     same URI, existing auth tokens still reference the previous hash
     (which the AS has cached).  New resource tokens reference the new
     hash.  This enables:

     *  *Infinite caching by the AS.* A document that verifies against its
        hash need never be re-fetched.
     *  *Permanent audit records.* An auth token carrying r3_s256
        identifies the exact authorization semantics that were approved,
        regardless of subsequent changes at the same URI.

draft-hardt-aauth-r3-00 11.2:
  11.2.  Hash Verification

     A party that fetches an R3 document MUST verify r3_s256 against it
     before using it.  Failure to verify allows a resource to serve
     different content than what was hashed in the resource token.

draft-hardt-aauth-r3-00 7.3:
  7.3.  Resource Token Extensions

     R3 extends the resource token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-resource+jwt)
     with two additional payload claims.  When a resource includes R3
     information, it MUST include both.

     The base claims are those of Resource Token Structure in AAuth
     Protocol ([I-D.hardt-oauth-aauth-protocol]) and are not restated
     here.  Note that aud is the PS URL in three-party access and the AS
     URL in four-party access, and that on a per-call challenge
     presented_jti names the auth token the request carried.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI where the
     AS and the PS fetch the R3 document, with a signed request
     Section 11.1. - *r3_s256* (REQUIRED for R3): The SHA-256 hash of the
     R3 document at r3_uri, base64url-encoded without padding.

     {
       "typ": "aa-resource+jwt",
       "alg": "Ed25519",
       "kid": "resource-key-1"
     }

     {
       "iss": "https://calendar.example.com",
       "dwk": "aauth-resource.json",
       "aud": "https://as.example.com",
       "jti": "rt-8f3a2b",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "presented_jti": "pt-3ab910",
       "agent_jkt": "NzbLsXh8uDCcd-6MNwXF4W_7noWXFZAfHkxZsRGC9Xs",
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "iat": 1741824000,
       "exp": 1741824300
     }

     Resource tokens MAY include both scope (as defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol])) and R3 claims.  When both are
     present, the auth token's issuer MUST enforce both independently.
-/
structure R3Ref where
  uri : Name
  digest : Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 4.2:
  4.2.  Operation Identifier Scope

     Operation identifiers are scoped to the discovery endpoint the
     resource advertises for that vocabulary in r3_vocabularies.  A
     resource advertises exactly one discovery endpoint per vocabulary,
     and each underlying format requires operation identifiers to be
     unique within a single definition (OpenAPI operationId within a
     document, MCP tool names within a server, GraphQL operation names
     within a schema, AsyncAPI operationId within a document).  Bare
     identifiers in r3_operations requests, R3 documents, and r3_granted/
     r3_per_call claims therefore resolve unambiguously against that one
     definition, and no additional qualifier appears in tokens.

     A resource that aggregates multiple backend services behind a single
     resource identifier MUST do one of the following: present them as one
     valid definition at the discovery endpoint (renaming colliding
     identifiers as needed to satisfy the format's uniqueness rules), or
     expose the services under separate resource identifiers (in which
     case the auth token's aud claim distinguishes them).  Identical
     identifiers at _different_ resources are already disambiguated by
     token binding: an auth token is bound to one resource via aud, and
     r3_uri/r3_s256 pin the exact R3 document the grant was drawn from.

draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.
-/
structure Operation where
  vocabulary : Name
  id : Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.
-/
structure OperationSet where
  vocabulary : Name
  operations : List Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9:
  9.  Auth Token Extensions

     R3 extends the auth token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-auth+jwt) with
     claims for audit provenance and vocabulary-based grants.  The
     resource can enforce authorization directly from these claims.

     The base claims are those of Auth Token Structure in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) and are not restated here.  The
     issuer is the AS in four-party access and the PS in three-party
     access Section 8.  An auth token carries no agent identifier; cnf
     binds it to one key, and the resource enforces against sub and the R3
     claims below.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI of the R3
     document that was in effect at approval time. - *r3_s256* (REQUIRED
     for R3): The SHA-256 hash of that R3 document. - *r3_granted*
     (REQUIRED for R3): Operations the issuer fully authorized.  The
     resource serves these immediately. - *r3_per_call* (OPTIONAL):
     Operations authorized in principle but requiring per-call approval
     based on the specific parameters the agent provides.

     {
       "typ": "aa-auth+jwt",
       "alg": "Ed25519",
       "kid": "as-key-1"
     }

     {
       "iss": "https://as.example.com",
       "dwk": "aauth-access.json",
       "aud": "https://calendar.example.com",
       "jti": "at-9d4c1e",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "r3_granted": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "list_calendar_events" },
           { "tool": "modify_calendar_event" }
         ]
       },
       "r3_per_call": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "create_calendar_event" }
         ]
       },
       "iat": 1741824000,
       "exp": 1741824900
     }

     *r3_uri* and *r3_s256* provide audit provenance: a permanent,
     verifiable record of which R3 document was in effect at approval
     time.  The issuer can verify the R3 document by fetching r3_uri and
     checking r3_s256.

     *r3_granted* and *r3_per_call* use the same vocabulary-specific
     operation format as the R3 document's operations field and the
     agent's r3_operations request:

     *  *vocabulary* (REQUIRED).  The vocabulary URI.
     *  *operations* (REQUIRED).  An array of operations using the
        vocabulary-specific structure.  The issuer MAY narrow the grant to
        fewer operations than defined in the R3 document.

     The distinction: r3_granted operations are fully authorized and the
     resource serves them. r3_per_call operations require the resource to
     challenge when the agent actually calls.  On the challenge the
     resource builds a *per-call proposal* Section 10 — a content-
     addressed document carrying the specific parameters of the call — and
     the issuer evaluates those concrete parameters before issuing a per-
     call auth token.

draft-hardt-aauth-r3-00 9.1:
  9.1.  Resource Enforcement

     The resource matches each incoming API call against the auth token
     claims:

     1.  *Match in r3_granted*: serve the request.
     2.  *Match in r3_per_call*: build a per-call proposal Section 10 and
         return AAuth-Requirement with a resource token referencing it.
         The issuer evaluates the specific call against the proposed
         parameters.
     3.  *No match*: reject the request.

     No token introspection or R3 document fetch is needed at enforcement
     time.  The resource uses the vocabulary it already understands.

     When r3_operations was not used (the agent received the resource
     token in a challenge rather than from the authorization endpoint),
     the issuer populates r3_granted and r3_per_call based on the
     operations defined in the R3 document and its own policy.  The issuer
     decides which operations to grant outright and which to make per-
     call.

draft-hardt-aauth-r3-00 11.5:
  11.5.  Operation Access Annotations Are Not Authorization

     An operation access annotation Section 5 is published in a document
     any agent can fetch, and it is a statement of expectation, not a
     grant.  A resource MUST NOT treat the presence of an annotation as
     evidence of anything about the caller, and MUST enforce every request
     against the credential actually presented and the claims it carries.
     An agent that has read an annotation has learned only what the
     resource expects to ask for.

     The converse also holds.  Annotations reveal which of a resource's
     operations are gated and which are metered.  That is the information
     the mechanism exists to publish, and a resource unwilling to disclose
     its authorization posture per operation omits the annotations and
     challenges at runtime instead.

draft-hardt-aauth-r3-00 11.6:
  11.6.  Grant Enforcement

     Resources MUST enforce r3_granted and r3_per_call claims in auth
     tokens.  Operations in r3_granted define fully authorized access.
     Operations in r3_per_call MUST trigger an AAuth-Requirement before
     being served.  The resource MUST reject API calls that do not match
     an operation in either claim.
-/
def OperationSet.matches (s : OperationSet) (op : Operation) : Prop :=
  op.vocabulary = s.vocabulary ∧ op.id ∈ s.operations

instance (s : OperationSet) (op : Operation) : Decidable (s.matches op) := by
  unfold OperationSet.matches
  infer_instance

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9:
  9.  Auth Token Extensions

     R3 extends the auth token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-auth+jwt) with
     claims for audit provenance and vocabulary-based grants.  The
     resource can enforce authorization directly from these claims.

     The base claims are those of Auth Token Structure in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) and are not restated here.  The
     issuer is the AS in four-party access and the PS in three-party
     access Section 8.  An auth token carries no agent identifier; cnf
     binds it to one key, and the resource enforces against sub and the R3
     claims below.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI of the R3
     document that was in effect at approval time. - *r3_s256* (REQUIRED
     for R3): The SHA-256 hash of that R3 document. - *r3_granted*
     (REQUIRED for R3): Operations the issuer fully authorized.  The
     resource serves these immediately. - *r3_per_call* (OPTIONAL):
     Operations authorized in principle but requiring per-call approval
     based on the specific parameters the agent provides.

     {
       "typ": "aa-auth+jwt",
       "alg": "Ed25519",
       "kid": "as-key-1"
     }

     {
       "iss": "https://as.example.com",
       "dwk": "aauth-access.json",
       "aud": "https://calendar.example.com",
       "jti": "at-9d4c1e",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "r3_granted": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "list_calendar_events" },
           { "tool": "modify_calendar_event" }
         ]
       },
       "r3_per_call": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "create_calendar_event" }
         ]
       },
       "iat": 1741824000,
       "exp": 1741824900
     }

     *r3_uri* and *r3_s256* provide audit provenance: a permanent,
     verifiable record of which R3 document was in effect at approval
     time.  The issuer can verify the R3 document by fetching r3_uri and
     checking r3_s256.

     *r3_granted* and *r3_per_call* use the same vocabulary-specific
     operation format as the R3 document's operations field and the
     agent's r3_operations request:

     *  *vocabulary* (REQUIRED).  The vocabulary URI.
     *  *operations* (REQUIRED).  An array of operations using the
        vocabulary-specific structure.  The issuer MAY narrow the grant to
        fewer operations than defined in the R3 document.

     The distinction: r3_granted operations are fully authorized and the
     resource serves them. r3_per_call operations require the resource to
     challenge when the agent actually calls.  On the challenge the
     resource builds a *per-call proposal* Section 10 — a content-
     addressed document carrying the specific parameters of the call — and
     the issuer evaluates those concrete parameters before issuing a per-
     call auth token.
-/
structure Grant where
  reference : R3Ref
  granted : OperationSet
  perCall : Option OperationSet
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.3.1:
  5.3.1.  Agent Token Structure

     An agent token is a JWT with typ: aa-agent+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: Agent provider URL
     *  dwk: aauth-agent.json
     *  cnf: jwk is the agent's public key
     *  exp: Agent tokens SHOULD NOT have a lifetime exceeding 24 hours.

     Required payload claims specific to agent tokens: - sub: Agent
     identifier (stable across key rotations)

     Optional payload claims: - ps: The HTTPS URL of the agent's person
     server.  Configured per agent instance.  When present, it tells a
     resource that the agent has a person server and which one, before the
     resource has verified a person token — enough to decide whether to
     challenge for one.  The PS of an issued authorization is the iss of
     the person token the resource verified Section 7.1.2, not this claim.
     This claim is distinct from iss (which identifies the agent provider
     that issued the token). - parent_agent: Sub-agent marker
     Section 10.2.  When present, the agent is a sub-agent and the value
     is the identifier of its parent agent.  A sub-agent MUST NOT request
     authorization directly; its parent obtains auth tokens on its behalf
     Section 10.2.

     Agent providers MAY include additional claims in the agent token.
     Companion specifications may define additional claims for use by PSes
     or ASes in policy evaluation — for example, software attestation,
     platform integrity, secure enclave status, workload identity
     assertions, or software publisher identity.  PSes and ASes MUST
     ignore unrecognized claims.
-/
structure AgentClaims where
  common : Common
  sub : Name
  key : Key
  ps : Option Name := none

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.2:
  7.1.2.  Person Token Structure

     A person token is a JWT with typ: aa-person+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: PS URL
     *  dwk: aauth-person.json
     *  cnf: jwk is the agent's public key
     *  exp: Person tokens MUST NOT have a lifetime exceeding 1 hour, and
        MUST NOT outlive the agent token presented when the token was
        requested, the upstream_token when the request carried one
        Section 10.1.1, or, when mission_s256 is present, the mission's
        expires_at Section 8.2.

     Required payload claims specific to person tokens:

     *  aud: The URL of the resource this token identifies the person to
     *  sub: Directed user identifier, with the same value the PS uses in
        the sub claim of auth tokens it issues for this aud Section 9.4.1

     Optional payload claims:

     *  mission_s256: The mission the agent is operating under Section 8,
        when the request named one.  The base64url-encoded SHA-256 hash of
        the approved mission JSON, without padding.
     *  tenant: Tenant identifier per OpenID Connect Enterprise Extensions
        1.0 [OpenID.Enterprise], declaring the organization the person
        belongs to.  It lets a resource apply organizational policy before
        it issues anything Section 13.10.  It is not part of the
        identifier; see Section 14.1.

     {
       "typ": "aa-person+jwt",
       "alg": "Ed25519",
       "kid": "ps-key-1"
     }

     {
       "iss": "https://ps.example",
       "dwk": "aauth-person.json",
       "aud": "https://resource.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "jti": "pt-3ab910",
       "iat": 1730217600,
       "exp": 1730221200
     }

     A person token MUST NOT contain scope or account.
-/
structure PersonClaims where
  common : Common
  bound : Bound

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.1:
  6.7.1.  Resource Token Structure

     A resource token is a JWT with typ: aa-resource+jwt.  Its header and
     the claims iss, dwk, jti, iat, and exp are as defined in
     Section 11.5.1, with iss the resource URL and dwk aauth-
     resource.json.  A resource token carries no cnf; agent_jkt binds it
     to the agent's key.

     Required payload claims specific to resource tokens:

     *  aud: The PS URL or the AS URL, as above.
     *  ps: The person server whose namespace sub belongs to: the iss of
        the person token the request carried, or the ps of the auth token
        it carried.
     *  sub: The sub of the token the request carried.
     *  presented_jti: The jti of the token the request carried: the
        person token on the first challenge of a grant, or the auth token
        on a step-up or per-call challenge.  The agent passes that token
        to the PS as presented_token Section 7.2.  Binding the resource
        token to one presented token is what makes mission stripping
        detectable Appendix C.1.9.

     *  agent_jkt: JWK Thumbprint ([RFC7638]) of the agent's current
        signing key.

     A resource token carries no agent identifier.  The recipient learns
     the agent's identity from the agent token that signs the token
     request.

     Optional payload claims:

     *  scope: Requested scopes, as a space-separated string.  Present
        unless a companion specification defines an authorization claim
        that replaces it, as R3 does ([I-D.hardt-aauth-r3]).
     *  account: Echoes the account parameter of the request that produced
        this token Section 11.11.
     *  login_hint: A hint about who the authorization is for, per
        [OpenID.Core] Section 3.1.2.1, for a resource that knows it.  The
        agent passes the value to its PS as the login_hint parameter of
        the token request Section 7.2 and MUST NOT alter it.  The PS MAY
        ignore it.  A resource MUST check the claims in the auth token it
        receives against what it asked for rather than assuming the hint
        was honored.
     *  mission_s256: REQUIRED when the presented token carried one,
        copied unchanged.
     *  tenant: Copied from the presented token when it carried one.
     *  interaction: Present when the resource requires its own user-
        facing flow, such as an OAuth authorization at a third-party
        service, before the PS can issue an auth token Section 7.2.3.
        Contains url, the HTTPS URL of the resource's interaction
        endpoint, and code, the interaction code to present there.

     Resource tokens SHOULD NOT have a lifetime exceeding 5 minutes.  A
     resource token's lifetime is independent of any mission it names: the
     PS verifies that the mission is active when it acts on the token.  If
     a resource token expires before it is redeemed, the agent MUST obtain
     a fresh one from the resource and submit a new token request.  The PS
     SHOULD remember prior consent decisions within a mission so the user
     is not re-prompted for the same resource and scope.  ASes are not
     required to enforce replay detection on resource tokens.
-/
structure ResourceClaims (f : Formats) where
  common : Common
  aud : Name
  identity : Identity
  presentedJti : Name
  agentJkt : Name
  scope : Option f.Scope
  account : Option Name
  loginHint : Option Name
  r3 : Option R3Ref

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.4.1:
  9.4.1.  Auth Token Structure

     An auth token is a JWT with typ: aa-auth+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: The URL of the server that issued the auth token — an AS
        (four-party) or a PS (three-party)
     *  dwk: aauth-access.json when issued by an AS, aauth-person.json
        when issued by a PS
     *  cnf: jwk is the agent's public key
     *  exp: Auth tokens MUST NOT have a lifetime exceeding 1 hour, MUST
        NOT expire later than the agent token used to obtain them
        Section 7.9, and MUST NOT expire later than the presented_token of
        the token request Section 7.2 and Section 9.1.1 — a person token,
        which the PS capped at the mission's expires_at when mission_s256
        is present Section 7.1.2, or an auth token bounded the same way in
        its turn.  When the token request carried upstream_token
        Section 10.1.1, the auth token MUST NOT expire later than that
        token either.  A PS-issued auth token carrying mission_s256 MUST
        NOT expire later than the mission's expires_at Section 8.2.

     Required payload claims specific to auth tokens: - aud: The URL of
     the resource the agent is authorized to access. - ps: The person
     server the person is represented by.  Equal to iss when a PS issued
     the token.  An intermediary acting as an agent routes its downstream
     token request here Section 10.1.1. - sub: Directed user identifier,
     copied from the resource token.  An opaque string, unique within iss,
     that identifies the person.  The PS SHOULD derive a pairwise
     pseudonymous value per resource (aud), so different resources see
     different values for the same person Section 14.1.  An auth token
     carries no agent identifier and no delegation chain. cnf binds it to
     one key, and the resource enforces against sub and scope.

     Optional payload claims: - scope: Authorized scopes, as a space-
     separated string of scope values consistent with [RFC9068]
     Section 2.2.3 - account: The account the authorization is for, copied
     from the resource token Section 11.11. - mission_s256: Copied from
     the resource token when it carried one.  Present when the auth token
     was issued in the context of a mission. - tenant: Tenant identifier
     per OpenID Connect Enterprise Extensions 1.0 [OpenID.Enterprise],
     declaring the organization the person belongs to. (iss, tenant)
     identifies the organization.  It is not part of the person's
     identifier, which is (iss, sub).

     The auth token MAY include additional claims registered in the IANA
     JSON Web Token Claims Registry [RFC7519] or defined in OpenID Connect
     Core 1.0 [OpenID.Core] Section 5.1.
-/
structure AuthClaims (f : Formats) where
  common : Common
  bound : Bound
  scope : Option f.Scope
  account : Option Name
  grant : Option Grant

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
inductive Claims (f : Formats) where
  | agent (claims : AgentClaims)
  | person (claims : PersonClaims)
  | resource (claims : ResourceClaims f)
  | auth (claims : AuthClaims f)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
def Claims.common : Claims f → Common
  | .agent c => c.common
  | .person c => c.common
  | .resource c => c.common
  | .auth c => c.common

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
structure Jwt (f : Formats) where
  claims : Claims f
  jose : f.Jose

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3.1:
  11.3.3.1.  Covered Components

     The signature MUST cover the following derived components and header
     fields:

     *  @method: The HTTP request method ([RFC9421], Section 2.2.1)
     *  @authority: The target host ([RFC9421], Section 2.2.3)
     *  @path: The request path ([RFC9421], Section 2.2.6)
     *  signature-key: The Signature-Key header value

     On a request carrying a body to a PS or AS endpoint, or to any
     revocation endpoint Section 11.12, the signature MUST additionally
     cover:

     *  content-digest: The Content-Digest header value ([RFC9530])
     *  content-type: The Content-Type header value

     A resource declares any further components it requires through
     additional_signature_components Section 11.2.4.  Servers MAY require
     further covered components; the agent learns of them from server
     metadata or from an invalid_input error response that includes
     required_input.  See Appendix C.2.4.

     The following example shows a fully bound request carrying a session
     token.  Token and key values are placeholders.

     GET /api/documents HTTP/1.1
     Host: resource.example
     Authorization: AAuth session-token-placeholder
     Signature-Input: sig=("@method" "@authority" "@path"
         "authorization" "signature-key");created=1730217600
     Signature: sig=:BASE64URL-SIGNATURE-PLACEHOLDER:
     Signature-Key: sig=jwt;jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ.PLACEHOLDER.PLACEHOLDER"
-/
/-- A signed body is parsed once. The HTTP adapter authenticates these same parsed
    components, including the signature-key label and original body where required. -/
inductive Component where
  | method | authority | path | signatureKey | contentDigest | contentType | query
  | extra (name : Name)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3.1:
  11.3.3.1.  Covered Components

     The signature MUST cover the following derived components and header
     fields:

     *  @method: The HTTP request method ([RFC9421], Section 2.2.1)
     *  @authority: The target host ([RFC9421], Section 2.2.3)
     *  @path: The request path ([RFC9421], Section 2.2.6)
     *  signature-key: The Signature-Key header value

     On a request carrying a body to a PS or AS endpoint, or to any
     revocation endpoint Section 11.12, the signature MUST additionally
     cover:

     *  content-digest: The Content-Digest header value ([RFC9530])
     *  content-type: The Content-Type header value

     A resource declares any further components it requires through
     additional_signature_components Section 11.2.4.  Servers MAY require
     further covered components; the agent learns of them from server
     metadata or from an invalid_input error response that includes
     required_input.  See Appendix C.2.4.

     The following example shows a fully bound request carrying a session
     token.  Token and key values are placeholders.

     GET /api/documents HTTP/1.1
     Host: resource.example
     Authorization: AAuth session-token-placeholder
     Signature-Input: sig=("@method" "@authority" "@path"
         "authorization" "signature-key");created=1730217600
     Signature: sig=:BASE64URL-SIGNATURE-PLACEHOLDER:
     Signature-Key: sig=jwt;jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ.PLACEHOLDER.PLACEHOLDER"
-/
inductive Method where
  | get | post | other (name : Name)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.2:
  11.1.2.  Endpoint and Other URLs

     The auth_token_endpoint, person_token_endpoint,
     authorization_endpoint, mission_endpoint, and callback_endpoint
     values MUST use the https scheme and MUST NOT contain a query string
     or a fragment.  The jwks_uri, tos_uri, policy_uri, logo_uri, and
     logo_dark_uri values MUST use the https scheme.

     One exception: when localhost_callback_allowed is true in the agent's
     metadata, the agent MAY use a loopback callback URL with the http
     scheme (http://localhost or http://127.0.0.1, any port) as the
     callback parameter to the interaction endpoint, in place of its
     callback_endpoint.
-/
structure Target where
  authority : Name
  path : Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.2:
  11.3.2.  Keying Material

     The signing key is conveyed in the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]).  Agents MUST use the jwt scheme,
     presenting a token that carries their public key in cnf; agents MUST
     NOT use the jwks_uri or hwk scheme for AAuth resource, PS, or AS
     requests.  Which token the agent presents depends on what the
     recipient needs to know.  All three carry the same key in cnf, so

     signature verification is identical.

       +==============+==================================+============+
       | Token        | Presented to                     | Asserts    |
       +==============+==================================+============+
       | Agent token  | the PS and the AP always; a      | which      |
       | Section 5.3  | resource for agent identity and  | agent      |
       |              | resource-managed access          |            |
       +--------------+----------------------------------+------------+
       | Person token | a resource, at its authorization | which      |
       | Section      | endpoint or where it requires    | person     |
       | 7.1.1        | the person's identity            |            |
       +--------------+----------------------------------+------------+
       | Auth token   | a resource, once it has          | what is    |
       | Section 9.4  | authorized the agent             | authorized |
       +--------------+----------------------------------+------------+

                                   Table 13

     A PS, AS, AP, or resource making a signed AAuth request in its own
     right, such as a PS-to-AS token request Section 9.1.1 or a revocation
     Section 11.12, MUST use the jwks_uri scheme.  The id parameter MUST
     be the server's issuer as published in its metadata Section 11.2, and
     dwk MUST be that metadata document's well-known name: aauth-
     person.json, aauth-access.json, aauth-agent.json, or aauth-
     resource.json.

     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     The recipient resolves id to the caller's identity, which is the iss
     of every token that server mints.  A resource that acts as an agent
     to reach a downstream resource Section 10.1 signs as an agent: it
     presents its own agent token under the jwt scheme.

     AAuth does not use the hwk scheme; the agent token is the minimum
     AAuth credential.  The jkt-jwt scheme is used only in the agent
     provider's key-refresh ceremony ([I-D.hardt-aauth-bootstrap]).
-/
inductive SignatureKey (f : Formats) where
  | jwt (token : Jwt f)
  | server (id : Name) (dwk : Metadata) (kid : Name)
  | unsupported (scheme : Name)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.
-/
structure SignatureInput (f : Formats) where
  created : Time
  covered : List Component
  key : SignatureKey f
  keyid : Option Name
  signature : f.Signature
  expires : Option Time := none

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.5:
  6.5.  Auth Token Required

     A resource that needs consent or policy for a scope answers with 401,
     requirement=auth-token, and a resource-token parameter carrying a
     resource token JWT Section 6.7.1:

     HTTP/1.1 401 Unauthorized
     AAuth-Requirement: requirement=auth-token; resource-token="eyJ..."

     A resource MUST use requirement=auth-token when an auth token is
     required, and the header MUST include the resource-token parameter.
     The agent MUST extract and verify the resource token Section 6.7.3
     and present it to its PS's auth token endpoint Section 7.2 to obtain
     an auth token.  It then retries, presenting the auth token via
     Signature-Key Section 9.4.2.

     A resource issues a resource token only after verifying a person
     token or an auth token on the request Section 6.7.  A request that
     carried neither is answered with requirement=person-token instead.  A
     resource MAY also send 402 Payment Required with the same header when
     payment is additionally required Section 11.6.

     A resource MAY return requirement=auth-token with a new resource
     token to a request that already carries an auth token, when the
     request needs more authorization than the token provides.  Agents
     MUST be prepared for this step-up at any time.

draft-hardt-oauth-aauth-protocol-11 6.5.1:
  6.5.1.  Deferred Delivery

     A resource MAY instead deliver the same requirement as a 202 Accepted
     deferred response Section 11.8, holding the invocation rather than
     requiring the agent to retry it:

     HTTP/1.1 202 Accepted
     Location: /pending/f7a3b9c
     Retry-After: 5
     Cache-Control: no-store
     AAuth-Requirement: requirement=auth-token; resource-token="eyJ..."

     {
       "status": "pending"
     }

     The agent obtains an auth token exactly as in the 401 case, then
     polls the pending URL with signed GET requests, presenting the auth
     token via Signature-Key once it holds one.  The resource executes the
     held invocation on the first poll that presents a valid auth token
     and answers with the invocation's response.

     Completion consumes the pending record.  The resource MUST retain the
     record, with the invocation's result, at least until the auth token's
     exp, and MUST answer a repeated presentation of the same auth token
     at the pending URL from that result rather than executing again: a
     response can be lost in transit, and the agent cannot otherwise tell
     "not executed" from "executed, response lost".  The record is keyed
     by the auth token's jti.  If the resource token expires before the
     agent obtains an auth token, the resource MAY include a fresh one in
     the AAuth-Requirement header of a later poll response.

     Which delivery to use is the resource's choice, per invocation.  The
     401 needs no state and works on any transport; the 202 suits a
     resource that can hold the invocation.  Agents MUST support both.
-/
inductive Delivery where
  | retry401 | hold202
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }
-/
structure Call (f : Formats) where
  operation : Operation
  parameters : f.Json

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.

draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }
-/
inductive Description (f : Formats) where
  | class (operations : OperationSet)
  | proposal (call : Call f)
  | release (call : Call f) (summary : f.Json)

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7:
  7.  R3 Document

     An R3 document is a JSON object published by the resource at a URI.
     It describes the authorization semantics for a class of access: what
     operations are covered (in vocabulary format), what the access means
     in human terms, and what consequences it carries.

     The document MUST be served over HTTPS.  The resource MUST require a
     valid HTTP Message Signature on requests to R3 document URIs, and
     MUST reject requests not signed by the AS or the PS entitled to that
     document Section 11.1.  Agents cannot fetch R3 documents.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [
         { "tool": "create_calendar_event" },
         { "tool": "modify_calendar_event" }
       ],
       "account": "dick@example.com",
       "display": {
         "summary": "Create and modify events on your work calendar (dick@example.com)",
         "implications": "Meetings can be scheduled or rescheduled. Existing events can be modified.",
         "data_accessed": "Event titles, times, attendees, and descriptions in the work calendar",
         "irreversible": "Sent meeting invitations cannot be unsent"
       }
     }

draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.

draft-hardt-aauth-r3-00 7.2:
  7.2.  Content Addressing

     The R3 hash (r3_s256) is computed as the SHA-256 hash of the bytes of
     the R3 document as served by the resource, base64url-encoded without
     padding.

     The resource's serialization is the document.  There is no
     canonicalization step — verifiers hash the bytes received over the
     wire, not a normalized form.  Resources MUST serialize the R3
     document once and serve those exact bytes verbatim on every request
     for the same r3_uri.  Re-serialization between hash computation and
     serving (e.g. middleware that parses and re-stringifies JSON, CDN
     minification, response framework helpers that reorder keys) will
     produce different bytes and break hash verification.  Resources that
     build R3 documents on the fly SHOULD persist the serialized bytes
     (e.g. in a key-value store keyed by r3_uri or r3_s256) rather than
     re-build the document per request.

     The r3_s256 hash is the document's identity, not the URI.  The AS
     caches documents by hash.  If a resource updates the document at the
     same URI, existing auth tokens still reference the previous hash
     (which the AS has cached).  New resource tokens reference the new
     hash.  This enables:

     *  *Infinite caching by the AS.* A document that verifies against its
        hash need never be re-fetched.
     *  *Permanent audit records.* An auth token carrying r3_s256
        identifies the exact authorization semantics that were approved,
        regardless of subsequent changes at the same URI.

draft-hardt-aauth-r3-00 11.2:
  11.2.  Hash Verification

     A party that fetches an R3 document MUST verify r3_s256 against it
     before using it.  Failure to verify allows a resource to serve
     different content than what was hashed in the resource token.
-/
structure Document (f : Formats) where
  reference : R3Ref
  bytes : f.Bytes
  description : Description f

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }
-/
structure Proposal (f : Formats) where
  reference : R3Ref
  bytes : f.Bytes
  call : Call f

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 10.1:
  10.1.  Proposal Document

     In addition to the R3 document fields Section 7, a per-call proposal
     carries:

     *operations* (REQUIRED).  The single r3_per_call operation being
     invoked, in the resource's vocabulary.

     *parameters* (REQUIRED).  The concrete parameters of the call,
     machine-readable, for the issuer to evaluate and the resource to
     bind.  A large or sensitive value MAY be represented by a digest
     object in place of the inline value:

     *  s256 (REQUIRED).  BASE64URL(SHA-256(value-bytes)) of the parameter
        value as it will be presented at call time.
     *  excerpt (OPTIONAL).  A short, human-readable excerpt of the value
        for display.
     *  media_type (OPTIONAL).  The media type of the value.

     *result* (OPTIONAL).  What the resource holds, present only when the
     resource has already run the operation and is seeking approval to
     release the result to the agent Section 10.4.  Its absence means the
     call has not run and the approval is for execution.

     Its members are resource-defined.  They describe the result in terms
     the issuer can evaluate and the PS can act on — how many records came
     back, which categories of data they hold — and they are what a later
     request from the same agent is judged against Section 10.4.  The
     result itself is not carried, and the prose a person reads belongs in
     display, as it does for any other proposal.

     *display* (RECOMMENDED).  Per-call human context for the user's
     approval decision.  In addition to the structured fields defined in
     Section 7, a proposal's display MAY include a detail Markdown string.
     The following sections are RECOMMENDED as a convention (not normative
     requirements): ## Action, ## To / ## Recipient, ## Details, ##
     Content (excerpt), ## Irreversible.

     {
       "vocabulary": "urn:aauth:vocabulary:mcp",
       "operations": [ { "tool": "send_email" } ],
       "parameters": {
         "to": "mom@example.com",
         "subject": "Dinner Sunday?",
         "body": { "s256": "aBcD…", "excerpt": "Hi Mom, are you free…", "media_type": "text/plain" }
       },
       "display": {
         "summary": "Send an email as you",
         "detail": "## Action\nSend an email\n\n## To\nmom@example.com\n\n## Details\nSubject: Dinner Sunday?\n\n## Content\nHi Mom, are you free…"
       }
     }

draft-hardt-aauth-r3-00 7.2:
  7.2.  Content Addressing

     The R3 hash (r3_s256) is computed as the SHA-256 hash of the bytes of
     the R3 document as served by the resource, base64url-encoded without
     padding.

     The resource's serialization is the document.  There is no
     canonicalization step — verifiers hash the bytes received over the
     wire, not a normalized form.  Resources MUST serialize the R3
     document once and serve those exact bytes verbatim on every request
     for the same r3_uri.  Re-serialization between hash computation and
     serving (e.g. middleware that parses and re-stringifies JSON, CDN
     minification, response framework helpers that reorder keys) will
     produce different bytes and break hash verification.  Resources that
     build R3 documents on the fly SHOULD persist the serialized bytes
     (e.g. in a key-value store keyed by r3_uri or r3_s256) rather than
     re-build the document per request.

     The r3_s256 hash is the document's identity, not the URI.  The AS
     caches documents by hash.  If a resource updates the document at the
     same URI, existing auth tokens still reference the previous hash
     (which the AS has cached).  New resource tokens reference the new
     hash.  This enables:

     *  *Infinite caching by the AS.* A document that verifies against its
        hash need never be re-fetched.
     *  *Permanent audit records.* An auth token carrying r3_s256
        identifies the exact authorization semantics that were approved,
        regardless of subsequent changes at the same URI.
-/
def Proposal.toDocument (proposal : Proposal f) : Document f :=
  ⟨proposal.reference, proposal.bytes, .proposal proposal.call⟩

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.2.1:
  7.2.1.  Auth Token Request

     The agent MUST make a signed POST to the PS's auth_token_endpoint
     with an HTTP Sig Section 11.3, presenting its agent token via the
     Signature-Key header under the jwt scheme.

     *Request parameters:*

     *  resource_token (REQUIRED): The resource token.

     *  presented_token (REQUIRED): The token the agent presented to the
        resource that issued resource_token, whose jti the resource
        token's presented_jti names Section 6.7.1: the person token on the
        first challenge of a grant, or the auth token on a step-up or per-
        call challenge.  The PS verifies it against the resource token
        Section 6.7.2 and, in four-party, passes it to the AS
        Section 9.1.1.  Its exp bounds the auth token issued
        Section 9.4.1.
     *  upstream_token (OPTIONAL): The person token or auth token the
        calling agent presented to the requester, used in call chaining
        Section 10.1.1.  The PS MUST verify it per Section 9.4.5.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        a parent agent requests authorization on behalf of one of its sub-
        agents Section 10.2.  The signing agent (the parent) MUST be named
        by the subagent_token's parent_agent.
     *  justification (OPTIONAL): A Markdown string declaring why access
        is being requested.  The PS SHOULD present it to the user during
        consent, MUST present it as agent-asserted content Section 7.4,
        and MUST sanitize it before rendering.  The PS MAY log it.  It is
        also the text the user's clarification questions are asked about
        Section 7.5.  This document does not yet define a section
        structure for the value Section 3.
     *  login_hint (OPTIONAL): Hint about who to authorize, per
        [OpenID.Core] Section 3.1.2.1.  When the resource token carries a
        login_hint Section 6.7.1 the agent sends that value unchanged.
     *  tenant (OPTIONAL): Tenant identifier, per OpenID Connect
        Enterprise Extensions 1.0 [OpenID.Enterprise].
     *  domain_hint (OPTIONAL): Domain hint, per OpenID Connect Enterprise
        Extensions 1.0 [OpenID.Enterprise].
     *  prompt (OPTIONAL): Space-delimited, case-sensitive list of values
        specifying whether the PS prompts the user for reauthentication
        and consent, per [OpenID.Core] Section 3.1.2.1.  Defined values:
        none, login, consent, select_account.
     *  platform (OPTIONAL): Identifier for the runtime platform the agent
        runs on.  The value MUST be from the AAuth Platform Value Registry
        Section 15.10.  Describes where the agent runs, not what security
        measures apply there.  For display at the consent screen and the
        connected-agents dashboard.  Agent-attested.
     *  device (OPTIONAL): Short human-readable string identifying the
        device or browser, for display so users can distinguish entries in
        their connected-agents dashboard (e.g., Chrome on macOS, Pixel 8
        (App)).  Opaque to receivers.  MUST consist of UTF-8 printable
        characters only and MUST NOT exceed 64 characters.  Agents MUST
        NOT include personally identifying information beyond what the
        user has chosen.  Agent-attested.
     *  capabilities (OPTIONAL): An array of capability values
        Section 11.7 the agent can handle for this request, the body
        equivalent of the AAuth-Capabilities header, which is not used on

        PS endpoints.  Within a mission, if omitted, the PS uses the
        values captured at approval Section 8.2; if present, it refreshes
        them for this request.

     *Example request:*

     POST /token HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Prefer: wait=45
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "resource_token": "eyJhbGc...",
       "presented_token": "eyJhbGc...",
       "justification": "Find available meeting times"
     }
-/
structure Issue (f : Formats) where
  challenge : Jwt f
  presented : Jwt f
  justification : Option f.Json := none
  loginHint : Option Name := none

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
structure Revocation where
  jti : Name
  exp : Time
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.2.1:
  7.2.1.  Auth Token Request

     The agent MUST make a signed POST to the PS's auth_token_endpoint
     with an HTTP Sig Section 11.3, presenting its agent token via the
     Signature-Key header under the jwt scheme.

     *Request parameters:*

     *  resource_token (REQUIRED): The resource token.

     *  presented_token (REQUIRED): The token the agent presented to the
        resource that issued resource_token, whose jti the resource
        token's presented_jti names Section 6.7.1: the person token on the
        first challenge of a grant, or the auth token on a step-up or per-
        call challenge.  The PS verifies it against the resource token
        Section 6.7.2 and, in four-party, passes it to the AS
        Section 9.1.1.  Its exp bounds the auth token issued
        Section 9.4.1.
     *  upstream_token (OPTIONAL): The person token or auth token the
        calling agent presented to the requester, used in call chaining
        Section 10.1.1.  The PS MUST verify it per Section 9.4.5.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        a parent agent requests authorization on behalf of one of its sub-
        agents Section 10.2.  The signing agent (the parent) MUST be named
        by the subagent_token's parent_agent.
     *  justification (OPTIONAL): A Markdown string declaring why access
        is being requested.  The PS SHOULD present it to the user during
        consent, MUST present it as agent-asserted content Section 7.4,
        and MUST sanitize it before rendering.  The PS MAY log it.  It is
        also the text the user's clarification questions are asked about
        Section 7.5.  This document does not yet define a section
        structure for the value Section 3.
     *  login_hint (OPTIONAL): Hint about who to authorize, per
        [OpenID.Core] Section 3.1.2.1.  When the resource token carries a
        login_hint Section 6.7.1 the agent sends that value unchanged.
     *  tenant (OPTIONAL): Tenant identifier, per OpenID Connect
        Enterprise Extensions 1.0 [OpenID.Enterprise].
     *  domain_hint (OPTIONAL): Domain hint, per OpenID Connect Enterprise
        Extensions 1.0 [OpenID.Enterprise].
     *  prompt (OPTIONAL): Space-delimited, case-sensitive list of values
        specifying whether the PS prompts the user for reauthentication
        and consent, per [OpenID.Core] Section 3.1.2.1.  Defined values:
        none, login, consent, select_account.
     *  platform (OPTIONAL): Identifier for the runtime platform the agent
        runs on.  The value MUST be from the AAuth Platform Value Registry
        Section 15.10.  Describes where the agent runs, not what security
        measures apply there.  For display at the consent screen and the
        connected-agents dashboard.  Agent-attested.
     *  device (OPTIONAL): Short human-readable string identifying the
        device or browser, for display so users can distinguish entries in
        their connected-agents dashboard (e.g., Chrome on macOS, Pixel 8
        (App)).  Opaque to receivers.  MUST consist of UTF-8 printable
        characters only and MUST NOT exceed 64 characters.  Agents MUST
        NOT include personally identifying information beyond what the
        user has chosen.  Agent-attested.
     *  capabilities (OPTIONAL): An array of capability values
        Section 11.7 the agent can handle for this request, the body
        equivalent of the AAuth-Capabilities header, which is not used on

        PS endpoints.  Within a mission, if omitted, the PS uses the
        values captured at approval Section 8.2; if present, it refreshes
        them for this request.

     *Example request:*

     POST /token HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Prefer: wait=45
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "resource_token": "eyJhbGc...",
       "presented_token": "eyJhbGc...",
       "justification": "Find available meeting times"
     }

draft-hardt-oauth-aauth-protocol-11 6.6:
  6.6.  Authorization Endpoint

     A resource MAY publish an authorization_endpoint in its metadata
     Section 11.2.4.  It lets an agent request access for a scope before
     calling the resource, instead of waiting for a challenge.  The agent
     MUST present a person token Section 7.1.1 via the Signature-Key
     header, and the resource MUST verify it Section 7.1.4.  A request
     without one is answered per Section 6.4.

     *Request parameters:*

     *  scope (REQUIRED): A space-separated string of scope values the
        agent is requesting Section 11.10.
     *  account (OPTIONAL): A string identifying which account at the
        resource the authorization is for, drawn from the resource's own
        account namespace Section 11.11.

     POST /authorize HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "scope": "data.read data.write"
     }

     The resource answers in one of two ways: it handles authorization
     itself, or it issues a resource token.

draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
inductive Body (f : Formats) where
  | authorize (scope : Option f.Scope) (account : Option Name)
  | authorizeOperations (operations : OperationSet) (scope : Option f.Scope) (account : Option Name)
  | invoke (call : Call f)
  | resourcePoll (pending : Name)
  | fetch (uri : Name)
  | issue (request : Issue f)
  | personPoll (pending : Name)
  | revoke (notice : Revocation)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3:
  11.3.3.  Signing (Agent)

     The agent creates an HTTP Message Signature ([RFC9421]) on each
     request, including the Signature-Key, Signature-Input, and Signature
     headers.

draft-hardt-oauth-aauth-protocol-11 7.2.1:
  7.2.1.  Auth Token Request

     The agent MUST make a signed POST to the PS's auth_token_endpoint
     with an HTTP Sig Section 11.3, presenting its agent token via the
     Signature-Key header under the jwt scheme.

     *Request parameters:*

     *  resource_token (REQUIRED): The resource token.

     *  presented_token (REQUIRED): The token the agent presented to the
        resource that issued resource_token, whose jti the resource
        token's presented_jti names Section 6.7.1: the person token on the
        first challenge of a grant, or the auth token on a step-up or per-
        call challenge.  The PS verifies it against the resource token
        Section 6.7.2 and, in four-party, passes it to the AS
        Section 9.1.1.  Its exp bounds the auth token issued
        Section 9.4.1.
     *  upstream_token (OPTIONAL): The person token or auth token the
        calling agent presented to the requester, used in call chaining
        Section 10.1.1.  The PS MUST verify it per Section 9.4.5.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        a parent agent requests authorization on behalf of one of its sub-
        agents Section 10.2.  The signing agent (the parent) MUST be named
        by the subagent_token's parent_agent.
     *  justification (OPTIONAL): A Markdown string declaring why access
        is being requested.  The PS SHOULD present it to the user during
        consent, MUST present it as agent-asserted content Section 7.4,
        and MUST sanitize it before rendering.  The PS MAY log it.  It is
        also the text the user's clarification questions are asked about
        Section 7.5.  This document does not yet define a section
        structure for the value Section 3.
     *  login_hint (OPTIONAL): Hint about who to authorize, per
        [OpenID.Core] Section 3.1.2.1.  When the resource token carries a
        login_hint Section 6.7.1 the agent sends that value unchanged.
     *  tenant (OPTIONAL): Tenant identifier, per OpenID Connect
        Enterprise Extensions 1.0 [OpenID.Enterprise].
     *  domain_hint (OPTIONAL): Domain hint, per OpenID Connect Enterprise
        Extensions 1.0 [OpenID.Enterprise].
     *  prompt (OPTIONAL): Space-delimited, case-sensitive list of values
        specifying whether the PS prompts the user for reauthentication
        and consent, per [OpenID.Core] Section 3.1.2.1.  Defined values:
        none, login, consent, select_account.
     *  platform (OPTIONAL): Identifier for the runtime platform the agent
        runs on.  The value MUST be from the AAuth Platform Value Registry
        Section 15.10.  Describes where the agent runs, not what security
        measures apply there.  For display at the consent screen and the
        connected-agents dashboard.  Agent-attested.
     *  device (OPTIONAL): Short human-readable string identifying the
        device or browser, for display so users can distinguish entries in
        their connected-agents dashboard (e.g., Chrome on macOS, Pixel 8
        (App)).  Opaque to receivers.  MUST consist of UTF-8 printable
        characters only and MUST NOT exceed 64 characters.  Agents MUST
        NOT include personally identifying information beyond what the
        user has chosen.  Agent-attested.
     *  capabilities (OPTIONAL): An array of capability values
        Section 11.7 the agent can handle for this request, the body
        equivalent of the AAuth-Capabilities header, which is not used on

        PS endpoints.  Within a mission, if omitted, the PS uses the
        values captured at approval Section 8.2; if present, it refreshes
        them for this request.

     *Example request:*

     POST /token HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Prefer: wait=45
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "resource_token": "eyJhbGc...",
       "presented_token": "eyJhbGc...",
       "justification": "Find available meeting times"
     }
-/
structure Request (f : Formats) where
  method : Method
  target : Target
  query : Option Name := none
  rawBody : Option f.Bytes := none
  signature : Option (SignatureInput f)
  body : Body f

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.9.1:
  11.9.1.  Authentication Errors

     A 401 response from any AAuth endpoint uses the Signature-Error
     header as defined in ([I-D.hardt-httpbis-signature-key]).  The
     header, not the response body, is the machine-readable carrier;
     agents MUST NOT depend on the body for signature error handling.  A
     server returning unsupported_scheme SHOULD include Accept-Signature-
     Scheme, and one returning unsupported_algorithm SHOULD include
     Accept-Signature-Alg Section 11.3.4.

draft-hardt-oauth-aauth-protocol-11 11.9.3:
  11.9.3.  Token Endpoint Error Codes

     +=========================+========+===============================+
     | Error                   | Status | Meaning                       |
     +=========================+========+===============================+
     | invalid_request         | 400    | Malformed JSON, missing       |
     |                         |        | required fields               |
     +-------------------------+--------+-------------------------------+
     | invalid_resource_token  | 400    | Resource token malformed or   |
     |                         |        | signature verification failed |
     +-------------------------+--------+-------------------------------+
     | expired_resource_token  | 400    | Resource token has expired    |
     +-------------------------+--------+-------------------------------+
     | revoked_resource_token  | 400    | The resource that issued the  |
     |                         |        | resource token has withdrawn  |
     |                         |        | it Section 11.12.  Terminal   |
     |                         |        | for that token: the agent     |
     |                         |        | MUST NOT resubmit it, and MAY |
     |                         |        | call the resource again.      |
     +-------------------------+--------+-------------------------------+
     | invalid_presented_token | 400    | Presented token malformed,    |
     |                         |        | signature verification        |
     |                         |        | failed, or its typ is neither |
     |                         |        | a person token nor an auth    |
     |                         |        | token Section 6.7.2           |
     +-------------------------+--------+-------------------------------+
     | expired_presented_token | 400    | The presented token has       |
     |                         |        | expired.  The agent obtains a |
     |                         |        | fresh person token, then a    |
     |                         |        | fresh resource token.         |
     +-------------------------+--------+-------------------------------+
     | revoked_presented_token | 400    | The presented token has been  |
     |                         |        | revoked by the server that    |
     |                         |        | issued it Section 11.12.  The |
     |                         |        | agent obtains a fresh person  |
     |                         |        | token, then a fresh resource  |
     |                         |        | token.                        |
     +-------------------------+--------+-------------------------------+

     | invalid_upstream_token  | 400    | Upstream token malformed,     |
     |                         |        | signature verification        |
     |                         |        | failed, or its aud is not the |
     |                         |        | requesting intermediary       |
     |                         |        | Section 9.4.5                 |
     +-------------------------+--------+-------------------------------+
     | expired_upstream_token  | 400    | The upstream token has        |
     |                         |        | expired.  The calling agent   |
     |                         |        | must re-authorize at the      |
     |                         |        | intermediary.                 |
     +-------------------------+--------+-------------------------------+
     | revoked_upstream_token  | 400    | The upstream token has been   |
     |                         |        | revoked, or the PS has        |
     |                         |        | revoked the calling agent's   |
     |                         |        | agent token or its binding to |
     |                         |        | the person Section 9.4.5.     |
     |                         |        | Terminal for that token.      |
     +-------------------------+--------+-------------------------------+
     | invalid_subagent_token  | 400    | Sub-agent token malformed,    |
     |                         |        | signature verification        |
     |                         |        | failed, its parent_agent does |
     |                         |        | not name the signing agent,   |
     |                         |        | or its iss is not the signing |
     |                         |        | agent's Section 10.2          |
     +-------------------------+--------+-------------------------------+
     | expired_subagent_token  | 400    | The sub-agent token has       |
     |                         |        | expired.  The parent obtains  |
     |                         |        | a fresh one.                  |
     +-------------------------+--------+-------------------------------+
     | revoked_subagent_token  | 400    | The sub-agent token has been  |
     |                         |        | revoked by its agent provider |
     |                         |        | Section 11.12.  Terminal for  |
     |                         |        | that token.                   |
     +-------------------------+--------+-------------------------------+
     | clock_skew              | 400    | A token carried as a request  |
     |                         |        | parameter has an iat further  |
     |                         |        | ahead of the verifier's clock |
     |                         |        | than the signature validity   |
     |                         |        | window Section 11.5.2.  A     |
     |                         |        | fresh token from the same     |
     |                         |        | issuer carries the same skew, |
     |                         |        | so the agent does not         |
     |                         |        | refresh; it MAY present the   |
     |                         |        | same token again once its iat |
     |                         |        | is within the window, using   |
     |                         |        | the response's Date header to |
     |                         |        | judge, or surfaces the error. |
     +-------------------------+--------+-------------------------------+

     | user_unreachable        | 403    | Terminal.  The PS has no      |
     |                         |        | channel to reach the user and |
     |                         |        | the agent did not declare the |
     |                         |        | interaction capability.       |
     +-------------------------+--------+-------------------------------+
     | as_unreachable          | 502    | PS token endpoint only.  The  |
     |                         |        | PS could not obtain an auth   |
     |                         |        | token from the access server  |
     |                         |        | named by the resource token's |
     |                         |        | aud: connection failure,      |
     |                         |        | timeout, a malformed          |
     |                         |        | response, or an auth token    |
     |                         |        | that fails delivery           |
     |                         |        | verification Section 9.1.3.   |
     |                         |        | The agent MAY retry with a    |
     |                         |        | fresh resource token after a  |
     |                         |        | backoff.  Distinct from an AS |
     |                         |        | denial, which the PS relays.  |
     +-------------------------+--------+-------------------------------+
     | server_error            | 500    | Internal error                |
     +-------------------------+--------+-------------------------------+

                                   Table 16

     Token-specific codes exist only for tokens carried as request
     parameters, and follow the pattern
     <invalid|expired|revoked>_<parameter>_token.  The token in the
     Signature-Key header has no codes in this table: when it fails, the
     response is 401 with Signature-Error Section 11.3.4.

     Example:

     HTTP/1.1 400 Bad Request
     Content-Type: application/problem+json

     {
       "error": "expired_resource_token",
       "detail": "The resource token expired; obtain a new
         resource token from the resource and retry."
     }
-/
inductive Error where
  | invalidSignature | invalidInput | unsupportedScheme | invalidKey
  | unsupportedAlgorithm | invalidJwt | expiredJwt | clockSkew | revokedJwt
  | wrongAudience | wrongKey | invalidResourceToken | expiredResourceToken | invalidPresentedToken
  | expiredPresentedToken | revokedResourceToken | revokedAgentToken
  | invalidDocument | missingGrant | badParameters
  | personTokenRequired | denied | gone | pendingExpired | capacity | unsupportedIssuer
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.2.2:
  7.2.2.  PS Response

     The PS returns one of:

     *Direct grant response* (200):

     {
       "auth_token": "eyJhbGc...",
       "expires_in": 3600
     }

     *User interaction required* (202): a deferred response with
     requirement=interaction Section 11.6.3, of the same shape as
     Section 6.2.  In four-party mode the PS may also pass a clarification
     from the AS through to the agent this way Section 9.1.

     An agent MAY have several token requests pending at the PS at once,
     for example when a mission needs several resources.  Each has its own
     pending URL and lifecycle, and the PS MUST handle them independently.
     How the PS manages concurrent user interactions, by batching consent
     prompts or serializing them, is its own choice.

draft-hardt-oauth-aauth-protocol-11 7.3:
  7.3.  User Interaction

     Issuing a token may require the person.  When a server responds with
     202 and requirement=interaction, the agent directs the user to the
     interaction url with the code, optionally relaying through its PS
     first, using the mechanics defined in Section 11.6.3 and
     Section 11.6.3.2.  Two details apply when the agent directs the user
     itself.

     When the agent has a browser, it MAY append a callback parameter,
     constructed from its callback_endpoint metadata:

     {url}?code={code}&callback={callback_url}

     When present, the server redirects the user's browser to the callback
     URL after the user completes the action.  Without it, the server
     displays a completion page and the agent relies on polling.

     The code is single-use: once the user arrives with a valid code, it
     is consumed.  The server hosting the interaction URL MAY instead
     complete the interaction over a channel it already controls, such as
     a notification the person taps, without the person visiting url or
     presenting code; the code is consumed at that completion, and the
     pending URL returns the terminal response Section 11.8.  Only the
     host of url can complete an interaction this way.
-/
inductive Decision where
  | approve | deny
  deriving DecidableEq, Repr

/- States no RFC rule: the model's capacity bounds on untrusted input lists; the draft sets none. -/
structure Limits where
  entries : Nat
  operations : Nat
  components : Nat
  window : Nat := 60
  pendingTTL : Nat := 300
  resultTTL : Nat := 60
  retryAfter : Nat := 0

/- States no RFC rule: the deployment choices the draft leaves open (window, tolerances, retained-result lifetime); each is quoted where it is used. -/
structure Profile where
  limits : Limits
  personServer : Name
  resource : Name
  agentProvider : Name
  authEndpoint : Target
  authorizationEndpoint : Target
  revokeEndpoint : Target
  personRevokeEndpoint : Option Target := none
  additional : List Component := []
  classReference : Option R3Ref := none
  /-- A permissive draft receiver may omit revocation entirely. This machine models receipt. -/
  revokeSkew : Nat := 0

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.

draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.
-/
/-- Adapters supply parsed-value and cryptographic predicates. A yes decision for JWT
    authentication binds all claims to the envelope; a yes decision for HTTP binds the
    signature to the chosen key, covered components and physical HTTP message.
    A document adapter validates the served bytes against the digest and parsed document.
    The parameter comparison covers both direct JSON values and digest-valued fields.
    `AAuth.Wire` states what each of these means on the wire, in the terms of the JOSE
    and HTTP Message Signatures protocol specifications. -/
structure Interface (f : Formats) where
  /-- The exact characters an interned identifier stands for. Identifier grammar
      (§§5.2, 11.1.1) is checked on these characters. -/
  text : Name → Text
  /-- The algorithm-determining members of a key's JWK, as received. -/
  jwk : Key → Jwk
  /-- The JOSE Implementation Requirements column: whether an identifier is "Prohibited". -/
  joseProhibited : Text → Bool
  /-- The interned name of a registered algorithm identifier other than Ed25519 and ES256. -/
  registeredAlgorithm : Text → Name
  /-- Whether the JWK of a registered algorithm other than Ed25519 and ES256 has the key
      type and curve its registration requires. -/
  otherAgrees : Jwk → Bool
  /-- The JWK is structurally valid and decodes to a public key of its algorithm
      (§§7.1.4, 9.4.3: "Reject missing cnf.jwk, kty, or type-specific members"). -/
  decodes : Key → Prop
  decodesOK : ∀ k, Decidable (decodes k)
  supports : Algorithm → Prop
  supportsAlgorithm : ∀ a, Decidable (supports a)
  authenticJwt : Jwt f → Prop
  jwtOK : ∀ j, Decidable (authenticJwt j)
  joseEq : DecidableEq f.Jose
  authenticHttp : Key → Request f → Prop
  httpOK : ∀ k r, Decidable (authenticHttp k r)
  authenticBody : Request f → Prop
  bodyOK : ∀ r, Decidable (authenticBody r)
  actorKey : Name → Metadata → Name → Option Key
  thumbprint : Key → Name
  signedResource : ResourceClaims f → f.Jose
  signedAuth : AuthClaims f → f.Jose
  loadDocument : R3Ref → Option (Document f)
  createProposal : Call f → Option (Document f)
  chooseDelivery : Call f → Delivery := fun _ => .hold202
  validDocument : Document f → Prop
  documentOK : ∀ d, Decidable (validDocument d)
  sameParameters : Call f → Call f → Prop
  parametersOK : ∀ a b, Decidable (sameParameters a b)
  scopeAllows : f.Scope → Operation → Prop
  scopeOK : ∀ s op, Decidable (scopeAllows s op)
  authorizeScope : Issue f → f.Scope → Decision := fun _ _ => .deny
  consent : Issue f → Document f → Decision
  classGrant : OperationSet → Grant
  execute : Call f → Name

/- States no RFC rule: the issuer's fresh values (time, key id, jti) for one issued token. -/
structure Stamp where
  now : Time
  jti : Name := 0
  kid : Name := 0
  pending : Name := 0

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.
-/
def permittedAlgorithm : Algorithm → Prop
  | .prohibited => False
  | _ => True

instance (a : Algorithm) : Decidable (permittedAlgorithm a) := by
  cases a <;> unfold permittedAlgorithm <;> infer_instance

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.

draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.

draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
/-- §11.5.2 step 4: "Verify iss is a valid server identifier Section 11.1.1." -/
def Interface.validIssuer (api : Interface f) (issuer : Name) : Prop :=
  Identifiers.serverIdentifier (api.text issuer) = true

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.
-/
def Interface.issuerOK (api : Interface f) (issuer : Name) : Decidable (api.validIssuer issuer) := by
  unfold Interface.validIssuer
  infer_instance

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
/-- §5.2: an agent identifier is `aauth:local@domain` in the domain of the agent
    provider that issued the agent token. -/
def Interface.validAgent (api : Interface f) (provider agent : Name) : Prop :=
  Identifiers.agentOfProvider (api.text provider) (api.text agent) = true

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
def Interface.agentOK (api : Interface f) (provider agent : Name) :
    Decidable (api.validAgent provider agent) := by
  unfold Interface.validAgent
  infer_instance

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.

draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.
-/
/-- §§5.2 and 11.1.1: "Implementations MUST perform exact string comparison" on agent
    and server identifiers. The machines compare interned names, so two names are equal
    exactly when their characters are. -/
def Interface.ExactComparison (api : Interface f) : Prop :=
  ∀ a b : Name, api.text a = api.text b → a = b

theorem Interface.exact_comparison (api : Interface f) (exact : api.ExactComparison)
    (a b : Name) : a = b ↔ api.text a = api.text b :=
  ⟨fun same => same ▸ rfl, exact a b⟩

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.
-/
/-- The algorithm §11.3.1 determines for a key from its JWK `alg` member. -/
def Interface.keyAlgorithm (api : Interface f) (key : Key) : Algorithm :=
  Algorithm.ofJose api.joseProhibited api.registeredAlgorithm (api.jwk key).alg

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.

draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.

draft-hardt-oauth-aauth-protocol-11 7.1.4:
  7.1.4.  Person Token Verification

     Verify the person token per Section 11.5.2, with typ aa-person+jwt
     and dwk aauth-person.json, then:

     1.  Verify aud matches the resource's own identifier.

     2.  cnf.jwk is REQUIRED.  Verify it matches the key used to sign the
         HTTP request, applying the same structural checks as auth token
         verification Section 9.4.3.2.

     A recipient MUST reject an aa-person+jwt wherever an auth token is
     required.  Only typ distinguishes the two Section 13.11.

     sub is unique within the issuer, not globally.  A resource MUST treat
     (iss, sub) as the identifier, MUST treat the value as opaque, and
     MUST NOT match a sub received from one issuer against a record
     established under another, however the values compare.
-/
/-- A key AAuth conveys or references is usable (§§11.3.1, 11.5.1): its algorithm is the
    one its `alg` member determines, that algorithm is present, fully specified and not
    refused, its `kty` and `crv` agree with it, and the JWK decodes to a public key. -/
def Interface.jwkOK (api : Interface f) (key : Key) : Prop :=
  key.algorithm = api.keyAlgorithm key ∧ permittedAlgorithm key.algorithm ∧
    (api.jwk key).agrees api.otherAgrees = true ∧ api.decodes key

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.1:
  11.3.1.  Signature Algorithms

     Every party MUST support Ed25519 ([RFC8032]) and SHOULD support
     ES256.  Algorithm identifiers are values from the IANA "JSON Web
     Signature and Encryption Algorithms" registry [IANA.JOSE.Algorithms],
     carried in the alg member of the JWK ([RFC7517]).

     Every key AAuth conveys or references is subject to the Algorithm
     Determination rules of the HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).  In particular:

     *  The alg member MUST be present and MUST be a fully-specified
        identifier, one that determines the signature operation
        completely, including curve and hash.  A verifier MUST reject a
        key whose alg is absent.
     *  The polymorphic EdDSA identifier MUST NOT be used.  Use Ed25519
        (or Ed448), which [RFC9864] registered as its fully-specified
        replacements.
     *  none, any algorithm whose JOSE Implementation Requirement is
        Prohibited, and symmetric algorithms (the oct key type and the
        HS256, HS384, and HS512 identifiers) MUST NOT be used.
     *  A verifier MUST reject a key whose kty or, where present, crv
        disagrees with its alg.

     ES256 is RECOMMENDED where a platform's keys are ECDSA on P-256, such
     as hardware-backed keys whose secure enclave does not offer Ed25519.
     The ML-DSA identifiers registered by [RFC9964] are fully specified
     and are used directly as the alg value.
-/
def Interface.keyOK (api : Interface f) (key : Key) : Decidable (api.jwkOK key) := by
  unfold Interface.jwkOK
  haveI := api.decodesOK key
  infer_instance

/-- Every identifier §§11.3.1 and 11.5.1 name as unusable is refused, whatever the
    registry and interning the adapter supplies; so is an absent `alg`. -/
theorem refused_algorithm_not_permitted (joseProhibited : Text → Bool) (registered : Text → Name)
    (name : Text) (refused : name ∈ refusedAlgorithmNames) :
    ¬ permittedAlgorithm (Algorithm.ofJose joseProhibited registered (some name)) := by
  simp only [refusedAlgorithmNames, List.mem_cons, List.not_mem_nil, or_false] at refused
  rcases refused with rfl | rfl | rfl | rfl | rfl <;>
    simp [Algorithm.ofJose, refusedAlgorithmNames, permittedAlgorithm]

theorem absent_algorithm_not_permitted (joseProhibited : Text → Bool) (registered : Text → Name) :
    ¬ permittedAlgorithm (Algorithm.ofJose joseProhibited registered none) := by
  simp [Algorithm.ofJose, permittedAlgorithm]

theorem prohibited_algorithm_not_permitted (joseProhibited : Text → Bool)
    (registered : Text → Name) (name : Text) (prohibited : joseProhibited name = true) :
    ¬ permittedAlgorithm (Algorithm.ofJose joseProhibited registered (some name)) ∨
      name = ['E', 'd', '2', '5', '5', '1', '9'] ∨ name = ['E', 'S', '2', '5', '6'] := by
  by_cases ed : name = ['E', 'd', '2', '5', '5', '1', '9']
  · exact .inr (.inl ed)
  · by_cases es : name = ['E', 'S', '2', '5', '6']
    · exact .inr (.inr es)
    · exact .inl (by simp [Algorithm.ofJose, ed, es, prohibited, permittedAlgorithm])

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.

draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.
-/
def jwtShape (kind : TokenKind) (metadata : Metadata) (c : Common) : Prop :=
  c.typ = kind ∧ c.dwk = metadata ∧ permittedAlgorithm c.alg

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.

draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.
-/
def lifetime (limit : Nat) (c : Common) : Prop :=
  c.exp.toNat ≤ c.iat.toNat + limit

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.

draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.
-/
def future (now exp : Time) : Prop := now.toNat < exp.toNat

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.
-/
def validateJwtClaims (api : Interface f) (kind : TokenKind)
    (metadata : Metadata) (token : Jwt f) : Except Error Unit :=
  let c := token.claims.common
  if c.typ ≠ kind ∨ c.dwk ≠ metadata ∨ ¬ permittedAlgorithm c.alg then
    .error .invalidJwt
  else if !(api.issuerOK c.iss).decide || !(api.jwtOK token).decide then .error .invalidJwt
  else if (kind = .person ∨ kind = .auth) ∧ ¬ (c.exp.toNat ≤ c.iat.toNat + 3600) then
    .error .invalidJwt
  else .ok ()

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.
-/
def validateExpiry (now exp : Time) : Except Error Unit :=
  if now.toNat < exp.toNat then .ok () else .error .expiredJwt

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.

draft-hardt-oauth-aauth-protocol-11 11.5.2:
  11.5.2.  Common JWT Verification

     Verify per [RFC7515] and [RFC7519]:

     1.  Decode the JWT header.  Verify typ is the expected type.
     2.  Verify dwk is the expected metadata document name.  Discover the
         issuer's JWKS via {iss}/.well-known/{dwk} per the HTTP Signature
         Keys specification ([I-D.hardt-httpbis-signature-key]) and
         Section 11.4.  Locate the key matching the JWT header kid and
         verify the JWT signature.

     3.  Verify exp is in the future, judged by the verifier's own clock.
         This document defines no tolerance for clock skew on exp.
     4.  Verify iss is a valid server identifier Section 11.1.1.

     iat is not a validity check.  A verifier MAY refuse a token whose iat
     is ahead of its clock by its own policy; the bound SHOULD be its
     signature validity window Section 11.3.4, 60 seconds by default.  A
     verifier that refuses answers clock_skew: in the body for a token
     carried as a request parameter Section 11.9.3, and as Signature-
     Error: error=clock_skew ([I-D.hardt-httpbis-signature-key]) for the
     token in the Signature-Key header.  A verifier MAY use iat to bound
     the age of a token by its own policy; this document defines no such
     bound. exp minus iat MUST NOT exceed the one-hour ceiling of a person
     token Section 7.1.2 or an auth token Section 9.4.1, and SHOULD NOT
     exceed the recommended lifetime of an agent token Section 5.3 or a
     resource token Section 6.7.1.

     The token's own section adds the checks specific to it.  A token
     presented in the Signature-Key header that fails any of these steps
     is a signature failure and is answered per Section 11.3.4; a token
     carried as a request parameter that fails is answered with the
     parameter's own error code Section 11.9.3.
-/
def validateJwt (api : Interface f) (now : Time) (kind : TokenKind)
    (metadata : Metadata) (token : Jwt f) : Except Error Unit := do
  validateJwtClaims api kind metadata token
  validateExpiry now token.claims.common.exp

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.4:
  7.1.4.  Person Token Verification

     Verify the person token per Section 11.5.2, with typ aa-person+jwt
     and dwk aauth-person.json, then:

     1.  Verify aud matches the resource's own identifier.

     2.  cnf.jwk is REQUIRED.  Verify it matches the key used to sign the
         HTTP request, applying the same structural checks as auth token
         verification Section 9.4.3.2.

     A recipient MUST reject an aa-person+jwt wherever an auth token is
     required.  Only typ distinguishes the two Section 13.11.

     sub is unique within the issuer, not globally.  A resource MUST treat
     (iss, sub) as the identifier, MUST treat the value as opaque, and
     MUST NOT match a sub received from one issuer against a record
     established under another, however the values compare.

draft-hardt-oauth-aauth-protocol-11 9.4.2:
  9.4.2.  Auth Token Usage

     Agents present auth tokens via the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]) under the jwt scheme:

     Signature-Key: sig=jwt;
         jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYXV0aCtqd3QiLCJraWQiOiJhcy1rZXktMSJ9..."

     Once an auth token has been issued for a resource, the agent presents
     the auth token (not the agent token) via Signature-Key on subsequent
     requests to that resource.  The auth token's cnf.jwk is the same key
     that signed the request, so HTTP Message Signature verification
     proceeds identically to the agent-token case.

draft-hardt-oauth-aauth-protocol-11 9.4.3.2:
  9.4.3.2.  Request-Context Binding

     2.  Verify aud matches the resource's own identifier.
     3.  cnf.jwk is REQUIRED.  If it is absent, or if its JWK is missing
         kty or the members required for that key type (e.g., crv and x
         for OKP keys; crv, x, and y for EC keys; n and e for RSA keys),
         reject the token as structurally incomplete before attempting key
         decoding.  If present but not parseable as a supported public
         key, reject it as invalid key material.  Otherwise verify cnf.jwk
         matches the key used to sign the HTTP request.
     4.  Verify sub is present, and that (iss, sub) matches or establishes
         the resource's record for this person Section 13.7.

draft-hardt-oauth-aauth-protocol-11 13.11:
  13.11.  Person Token Is Not Authorization

     A PS-issued auth token and a person token carry the same iss, dwk,
     aud, sub, and cnf.  Only typ distinguishes them.  A resource that
     verifies the signature and reads sub without checking typ accepts a
     person token wherever it accepts an auth token.

     Implementations MUST check typ before acting on any AAuth JWT, and
     MUST reject aa-person+jwt where an auth token is required
     Section 7.1.4.  Deployments SHOULD test this case explicitly; it
     fails open. upstream_token is not such a place: it accepts either
     type, and the recipient reads typ to choose the verification
     Section 9.4.5.
-/
def validateBinding (api : Interface f) (aud : Name) (key : Key) (b : Bound) :
    Except Error Unit := do
  if b.aud ≠ aud then throw .wrongAudience
  if !(api.keyOK b.key).decide then throw .invalidKey
  if b.key ≠ key then throw .wrongKey
  return ()

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.2:
  6.7.2.  Resource Token Verification

     Verify the resource token per Section 11.5.2, with typ aa-
     resource+jwt and dwk aauth-resource.json, then:

     1.  Verify aud matches the recipient's own identifier (the PS in
         three-party, or the AS in four-party).

     2.  Verify agent_jkt matches the JWK Thumbprint of the key used to
         sign the HTTP request.  For a parent-mediated sub-agent
         authorization Section 10.2, verify it against the
         subagent_token's cnf.jwk instead, since the parent signs the
         request.
     3.  Verify the presented_token from the token request Section 7.2 and
         Section 9.1.1 by its typ: a person token (aa-person+jwt) per
         Section 7.1.4 or an auth token (aa-auth+jwt) per Section 9.4.3,
         with two substitutions: aud MUST equal the resource token's iss
         rather than the verifier's own identifier, and cnf.jwk MUST match
         the resource token's agent_jkt rather than the key that signed
         the request.  The resource's record check on sub does not apply.
         A token that fails is rejected with invalid_presented_token, or
         expired_presented_token when only exp fails.  Then verify that
         the presented token's jti equals presented_jti, that its iss
         (person token) or ps (auth token) equals the resource token's ps,
         and that its sub, mission_s256, and tenant match the resource
         token's exactly, rejecting the resource token with
         invalid_resource_token on any mismatch or omission.  A mismatch
         against a token that verifies is evidence of tampering and SHOULD
         be surfaced to operators.  A PS MUST verify that ps names itself;
         an AS MUST verify that ps names the PS that sent the token
         request.
     4.  If mission_s256 is present, a PS MUST verify the mission is
         active and that the current time precedes its expires_at where
         one is set.
-/
inductive Presented (f : Formats) where
  | person (value : PersonClaims)
  | auth (value : AuthClaims f)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.2:
  6.7.2.  Resource Token Verification

     Verify the resource token per Section 11.5.2, with typ aa-
     resource+jwt and dwk aauth-resource.json, then:

     1.  Verify aud matches the recipient's own identifier (the PS in
         three-party, or the AS in four-party).

     2.  Verify agent_jkt matches the JWK Thumbprint of the key used to
         sign the HTTP request.  For a parent-mediated sub-agent
         authorization Section 10.2, verify it against the
         subagent_token's cnf.jwk instead, since the parent signs the
         request.
     3.  Verify the presented_token from the token request Section 7.2 and
         Section 9.1.1 by its typ: a person token (aa-person+jwt) per
         Section 7.1.4 or an auth token (aa-auth+jwt) per Section 9.4.3,
         with two substitutions: aud MUST equal the resource token's iss
         rather than the verifier's own identifier, and cnf.jwk MUST match
         the resource token's agent_jkt rather than the key that signed
         the request.  The resource's record check on sub does not apply.
         A token that fails is rejected with invalid_presented_token, or
         expired_presented_token when only exp fails.  Then verify that
         the presented token's jti equals presented_jti, that its iss
         (person token) or ps (auth token) equals the resource token's ps,
         and that its sub, mission_s256, and tenant match the resource
         token's exactly, rejecting the resource token with
         invalid_resource_token on any mismatch or omission.  A mismatch
         against a token that verifies is evidence of tampering and SHOULD
         be surfaced to operators.  A PS MUST verify that ps names itself;
         an AS MUST verify that ps names the PS that sent the token
         request.
     4.  If mission_s256 is present, a PS MUST verify the mission is
         active and that the current time precedes its expires_at where
         one is set.
-/
def Presented.common : Presented f → Common
  | .person c => c.common
  | .auth c => c.common

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.2:
  6.7.2.  Resource Token Verification

     Verify the resource token per Section 11.5.2, with typ aa-
     resource+jwt and dwk aauth-resource.json, then:

     1.  Verify aud matches the recipient's own identifier (the PS in
         three-party, or the AS in four-party).

     2.  Verify agent_jkt matches the JWK Thumbprint of the key used to
         sign the HTTP request.  For a parent-mediated sub-agent
         authorization Section 10.2, verify it against the
         subagent_token's cnf.jwk instead, since the parent signs the
         request.
     3.  Verify the presented_token from the token request Section 7.2 and
         Section 9.1.1 by its typ: a person token (aa-person+jwt) per
         Section 7.1.4 or an auth token (aa-auth+jwt) per Section 9.4.3,
         with two substitutions: aud MUST equal the resource token's iss
         rather than the verifier's own identifier, and cnf.jwk MUST match
         the resource token's agent_jkt rather than the key that signed
         the request.  The resource's record check on sub does not apply.
         A token that fails is rejected with invalid_presented_token, or
         expired_presented_token when only exp fails.  Then verify that
         the presented token's jti equals presented_jti, that its iss
         (person token) or ps (auth token) equals the resource token's ps,
         and that its sub, mission_s256, and tenant match the resource
         token's exactly, rejecting the resource token with
         invalid_resource_token on any mismatch or omission.  A mismatch
         against a token that verifies is evidence of tampering and SHOULD
         be surfaced to operators.  A PS MUST verify that ps names itself;
         an AS MUST verify that ps names the PS that sent the token
         request.
     4.  If mission_s256 is present, a PS MUST verify the mission is
         active and that the current time precedes its expires_at where
         one is set.
-/
def Presented.bound : Presented f → Bound
  | .person c => c.bound
  | .auth c => c.bound

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6.7.2:
  6.7.2.  Resource Token Verification

     Verify the resource token per Section 11.5.2, with typ aa-
     resource+jwt and dwk aauth-resource.json, then:

     1.  Verify aud matches the recipient's own identifier (the PS in
         three-party, or the AS in four-party).

     2.  Verify agent_jkt matches the JWK Thumbprint of the key used to
         sign the HTTP request.  For a parent-mediated sub-agent
         authorization Section 10.2, verify it against the
         subagent_token's cnf.jwk instead, since the parent signs the
         request.
     3.  Verify the presented_token from the token request Section 7.2 and
         Section 9.1.1 by its typ: a person token (aa-person+jwt) per
         Section 7.1.4 or an auth token (aa-auth+jwt) per Section 9.4.3,
         with two substitutions: aud MUST equal the resource token's iss
         rather than the verifier's own identifier, and cnf.jwk MUST match
         the resource token's agent_jkt rather than the key that signed
         the request.  The resource's record check on sub does not apply.
         A token that fails is rejected with invalid_presented_token, or
         expired_presented_token when only exp fails.  Then verify that
         the presented token's jti equals presented_jti, that its iss
         (person token) or ps (auth token) equals the resource token's ps,
         and that its sub, mission_s256, and tenant match the resource
         token's exactly, rejecting the resource token with
         invalid_resource_token on any mismatch or omission.  A mismatch
         against a token that verifies is evidence of tampering and SHOULD
         be surfaced to operators.  A PS MUST verify that ps names itself;
         an AS MUST verify that ps names the PS that sent the token
         request.
     4.  If mission_s256 is present, a PS MUST verify the mission is
         active and that the current time precedes its expires_at where
         one is set.

draft-hardt-oauth-aauth-protocol-11 11.9.3:
  11.9.3.  Token Endpoint Error Codes

     +=========================+========+===============================+
     | Error                   | Status | Meaning                       |
     +=========================+========+===============================+
     | invalid_request         | 400    | Malformed JSON, missing       |
     |                         |        | required fields               |
     +-------------------------+--------+-------------------------------+
     | invalid_resource_token  | 400    | Resource token malformed or   |
     |                         |        | signature verification failed |
     +-------------------------+--------+-------------------------------+
     | expired_resource_token  | 400    | Resource token has expired    |
     +-------------------------+--------+-------------------------------+
     | revoked_resource_token  | 400    | The resource that issued the  |
     |                         |        | resource token has withdrawn  |
     |                         |        | it Section 11.12.  Terminal   |
     |                         |        | for that token: the agent     |
     |                         |        | MUST NOT resubmit it, and MAY |
     |                         |        | call the resource again.      |
     +-------------------------+--------+-------------------------------+
     | invalid_presented_token | 400    | Presented token malformed,    |
     |                         |        | signature verification        |
     |                         |        | failed, or its typ is neither |
     |                         |        | a person token nor an auth    |
     |                         |        | token Section 6.7.2           |
     +-------------------------+--------+-------------------------------+
     | expired_presented_token | 400    | The presented token has       |
     |                         |        | expired.  The agent obtains a |
     |                         |        | fresh person token, then a    |
     |                         |        | fresh resource token.         |
     +-------------------------+--------+-------------------------------+
     | revoked_presented_token | 400    | The presented token has been  |
     |                         |        | revoked by the server that    |
     |                         |        | issued it Section 11.12.  The |
     |                         |        | agent obtains a fresh person  |
     |                         |        | token, then a fresh resource  |
     |                         |        | token.                        |
     +-------------------------+--------+-------------------------------+

     | invalid_upstream_token  | 400    | Upstream token malformed,     |
     |                         |        | signature verification        |
     |                         |        | failed, or its aud is not the |
     |                         |        | requesting intermediary       |
     |                         |        | Section 9.4.5                 |
     +-------------------------+--------+-------------------------------+
     | expired_upstream_token  | 400    | The upstream token has        |
     |                         |        | expired.  The calling agent   |
     |                         |        | must re-authorize at the      |
     |                         |        | intermediary.                 |
     +-------------------------+--------+-------------------------------+
     | revoked_upstream_token  | 400    | The upstream token has been   |
     |                         |        | revoked, or the PS has        |
     |                         |        | revoked the calling agent's   |
     |                         |        | agent token or its binding to |
     |                         |        | the person Section 9.4.5.     |
     |                         |        | Terminal for that token.      |
     +-------------------------+--------+-------------------------------+
     | invalid_subagent_token  | 400    | Sub-agent token malformed,    |
     |                         |        | signature verification        |
     |                         |        | failed, its parent_agent does |
     |                         |        | not name the signing agent,   |
     |                         |        | or its iss is not the signing |
     |                         |        | agent's Section 10.2          |
     +-------------------------+--------+-------------------------------+
     | expired_subagent_token  | 400    | The sub-agent token has       |
     |                         |        | expired.  The parent obtains  |
     |                         |        | a fresh one.                  |
     +-------------------------+--------+-------------------------------+
     | revoked_subagent_token  | 400    | The sub-agent token has been  |
     |                         |        | revoked by its agent provider |
     |                         |        | Section 11.12.  Terminal for  |
     |                         |        | that token.                   |
     +-------------------------+--------+-------------------------------+
     | clock_skew              | 400    | A token carried as a request  |
     |                         |        | parameter has an iat further  |
     |                         |        | ahead of the verifier's clock |
     |                         |        | than the signature validity   |
     |                         |        | window Section 11.5.2.  A     |
     |                         |        | fresh token from the same     |
     |                         |        | issuer carries the same skew, |
     |                         |        | so the agent does not         |
     |                         |        | refresh; it MAY present the   |
     |                         |        | same token again once its iat |
     |                         |        | is within the window, using   |
     |                         |        | the response's Date header to |
     |                         |        | judge, or surfaces the error. |
     +-------------------------+--------+-------------------------------+

     | user_unreachable        | 403    | Terminal.  The PS has no      |
     |                         |        | channel to reach the user and |
     |                         |        | the agent did not declare the |
     |                         |        | interaction capability.       |
     +-------------------------+--------+-------------------------------+
     | as_unreachable          | 502    | PS token endpoint only.  The  |
     |                         |        | PS could not obtain an auth   |
     |                         |        | token from the access server  |
     |                         |        | named by the resource token's |
     |                         |        | aud: connection failure,      |
     |                         |        | timeout, a malformed          |
     |                         |        | response, or an auth token    |
     |                         |        | that fails delivery           |
     |                         |        | verification Section 9.1.3.   |
     |                         |        | The agent MAY retry with a    |
     |                         |        | fresh resource token after a  |
     |                         |        | backoff.  Distinct from an AS |
     |                         |        | denial, which the PS relays.  |
     +-------------------------+--------+-------------------------------+
     | server_error            | 500    | Internal error                |
     +-------------------------+--------+-------------------------------+

                                   Table 16

     Token-specific codes exist only for tokens carried as request
     parameters, and follow the pattern
     <invalid|expired|revoked>_<parameter>_token.  The token in the
     Signature-Key header has no codes in this table: when it fails, the
     response is 401 with Signature-Error Section 11.3.4.

     Example:

     HTTP/1.1 400 Bad Request
     Content-Type: application/problem+json

     {
       "error": "expired_resource_token",
       "detail": "The resource token expired; obtain a new
         resource token from the resource and retry."
     }
-/
/-- Protocol §6.7.2 distinguishes expiry alone from an invalid presented token. -/
def validateBoundJwt (api : Interface f) (now : Time) (aud : Name) (key : Key)
    (kind : TokenKind) (token : Jwt f) (bound : Bound) : Except Error Unit := do
  validateJwtClaims api kind .person token
  validateBinding api aud key bound
  let common := token.claims.common
  if common.iss ≠ bound.identity.ps then throw .invalidJwt
  validateExpiry now common.exp

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.4:
  7.1.4.  Person Token Verification

     Verify the person token per Section 11.5.2, with typ aa-person+jwt
     and dwk aauth-person.json, then:

     1.  Verify aud matches the resource's own identifier.

     2.  cnf.jwk is REQUIRED.  Verify it matches the key used to sign the
         HTTP request, applying the same structural checks as auth token
         verification Section 9.4.3.2.

     A recipient MUST reject an aa-person+jwt wherever an auth token is
     required.  Only typ distinguishes the two Section 13.11.

     sub is unique within the issuer, not globally.  A resource MUST treat
     (iss, sub) as the identifier, MUST treat the value as opaque, and
     MUST NOT match a sub received from one issuer against a record
     established under another, however the values compare.

draft-hardt-oauth-aauth-protocol-11 9.4.2:
  9.4.2.  Auth Token Usage

     Agents present auth tokens via the Signature-Key header
     ([I-D.hardt-httpbis-signature-key]) under the jwt scheme:

     Signature-Key: sig=jwt;
         jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYXV0aCtqd3QiLCJraWQiOiJhcy1rZXktMSJ9..."

     Once an auth token has been issued for a resource, the agent presents
     the auth token (not the agent token) via Signature-Key on subsequent
     requests to that resource.  The auth token's cnf.jwk is the same key
     that signed the request, so HTTP Message Signature verification
     proceeds identically to the agent-token case.

draft-hardt-oauth-aauth-protocol-11 9.4.3.2:
  9.4.3.2.  Request-Context Binding

     2.  Verify aud matches the resource's own identifier.
     3.  cnf.jwk is REQUIRED.  If it is absent, or if its JWK is missing
         kty or the members required for that key type (e.g., crv and x
         for OKP keys; crv, x, and y for EC keys; n and e for RSA keys),
         reject the token as structurally incomplete before attempting key
         decoding.  If present but not parseable as a supported public
         key, reject it as invalid key material.  Otherwise verify cnf.jwk
         matches the key used to sign the HTTP request.
     4.  Verify sub is present, and that (iss, sub) matches or establishes
         the resource's record for this person Section 13.7.

draft-hardt-oauth-aauth-protocol-11 13.11:
  13.11.  Person Token Is Not Authorization

     A PS-issued auth token and a person token carry the same iss, dwk,
     aud, sub, and cnf.  Only typ distinguishes them.  A resource that
     verifies the signature and reads sub without checking typ accepts a
     person token wherever it accepts an auth token.

     Implementations MUST check typ before acting on any AAuth JWT, and
     MUST reject aa-person+jwt where an auth token is required
     Section 7.1.4.  Deployments SHOULD test this case explicitly; it
     fails open. upstream_token is not such a place: it accepts either
     type, and the recipient reads typ to choose the verification
     Section 9.4.5.
-/
def validatePresented (api : Interface f) (now : Time) (aud : Name) (key : Key)
    (token : Jwt f) : Except Error (Presented f) := do
  match token.claims with
  | .person c =>
    validateBoundJwt api now aud key .person token c.bound
    return .person c
  | .auth c =>
    validateBoundJwt api now aud key .auth token c.bound
    return .auth c
  | _ => throw .invalidJwt

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3:
  11.3.3.  Signing (Agent)

     The agent creates an HTTP Message Signature ([RFC9421]) on each
     request, including the Signature-Key, Signature-Input, and Signature
     headers.

draft-hardt-oauth-aauth-protocol-11 11.3.3.2:
  11.3.3.2.  Signature Parameters

     The Signature-Input header ([RFC9421], Section 4.1) MUST include:

     *  created: Signature creation timestamp as an Integer (Unix time).
        The agent MUST set this to the current time.

     Agents MUST NOT include the alg signature parameter, and verifiers
     MUST ignore it if present, per [RFC9421], Section 3.3.7; the
     algorithm is determined from the key Section 11.3.1.

     Agents SHOULD NOT include the keyid parameter ([RFC9421],
     Section 5.1).  If keyid is present for a label that also appears in
     Signature-Key, the two MUST identify the same key, and the verifier
     MUST take the key from Signature-Key.
-/
def requiredComponents : List Component := [.method, .authority, .path, .signatureKey]

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3.1:
  11.3.3.1.  Covered Components

     The signature MUST cover the following derived components and header
     fields:

     *  @method: The HTTP request method ([RFC9421], Section 2.2.1)
     *  @authority: The target host ([RFC9421], Section 2.2.3)
     *  @path: The request path ([RFC9421], Section 2.2.6)
     *  signature-key: The Signature-Key header value

     On a request carrying a body to a PS or AS endpoint, or to any
     revocation endpoint Section 11.12, the signature MUST additionally
     cover:

     *  content-digest: The Content-Digest header value ([RFC9530])
     *  content-type: The Content-Type header value

     A resource declares any further components it requires through
     additional_signature_components Section 11.2.4.  Servers MAY require
     further covered components; the agent learns of them from server
     metadata or from an invalid_input error response that includes
     required_input.  See Appendix C.2.4.

     The following example shows a fully bound request carrying a session
     token.  Token and key values are placeholders.

     GET /api/documents HTTP/1.1
     Host: resource.example
     Authorization: AAuth session-token-placeholder
     Signature-Input: sig=("@method" "@authority" "@path"
         "authorization" "signature-key");created=1730217600
     Signature: sig=:BASE64URL-SIGNATURE-PLACEHOLDER:
     Signature-Key: sig=jwt;jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ.PLACEHOLDER.PLACEHOLDER"

draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
inductive BodyCoverage where
  | optional | mandatory
  deriving DecidableEq

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3:
  11.3.3.  Signing (Agent)

     The agent creates an HTTP Message Signature ([RFC9421]) on each
     request, including the Signature-Key, Signature-Input, and Signature
     headers.

draft-hardt-oauth-aauth-protocol-11 11.3.3.2:
  11.3.3.2.  Signature Parameters

     The Signature-Input header ([RFC9421], Section 4.1) MUST include:

     *  created: Signature creation timestamp as an Integer (Unix time).
        The agent MUST set this to the current time.

     Agents MUST NOT include the alg signature parameter, and verifiers
     MUST ignore it if present, per [RFC9421], Section 3.3.7; the
     algorithm is determined from the key Section 11.3.1.

     Agents SHOULD NOT include the keyid parameter ([RFC9421],
     Section 5.1).  If keyid is present for a label that also appears in
     Signature-Key, the two MUST identify the same key, and the verifier
     MUST take the key from Signature-Key.
-/
def covers (actual required : List Component) : Prop :=
  required.all actual.contains = true

instance (actual required : List Component) : Decidable (covers actual required) := by
  unfold covers
  infer_instance

/- States no RFC rule: a list is within a capacity bound. -/
/-- Stops after the first element beyond the limit, also for rejected input. -/
def listFits : Nat → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, _ :: tail => listFits n tail

theorem list_fits_exact (n : Nat) (xs : List α) :
    listFits n xs = true ↔ xs.length ≤ n := by
  induction xs generalizing n with
  | nil => simp [listFits]
  | cons x xs ih =>
    cases n with
    | zero => simp [listFits]
    | succ n => simp [listFits, ih, Nat.succ_le_succ_iff]

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.

draft-hardt-oauth-aauth-protocol-11 11.3.4.2:
  11.3.4.2.  Freshness and Replay

     The created parameter is the primary replay defense: a captured
     signature becomes unusable once the validity window closes. expires
     is OPTIONAL; servers MUST honor it when present and MUST reject
     requests where expires is in the past.

     Within the validity window, a verifier MAY maintain a short-lived
     cache keyed by (signing-key-thumbprint, created, @method, @authority,
     @path) for the duration of the window, rejecting duplicate tuples.
     PSes and ASes are NOT required to maintain replay caches for resource
     tokens Section 6, which are consumed in a single token request.  This
     profile defines no nonce mechanism.

     A verifier that first sees a signed artifact after a delay, such as a
     batch pipeline or store-and-forward, uses the signed created as the
     signing-time anchor: it verifies that the presented token was valid
     at created, and applies its own policy for how much created-to-
     verification skew it accepts.  A replay cache at such a verifier MUST
     span the skew it accepts.
-/
def validateHttpProof (p : Profile) (api : Interface f) (now : Time) (r : Request f)
    (key : Key) (s : SignatureInput f) : Except Error Unit := do
  if s.created.toNat + p.limits.window < now.toNat then throw .invalidSignature
  if now.toNat + p.limits.window < s.created.toNat then throw .clockSkew
  if let some expiry := s.expires then
    if expiry.toNat < now.toNat then throw .invalidSignature
  if let some id := s.keyid then
    if id ≠ key.id then throw .invalidKey
  if !(decide (permittedAlgorithm key.algorithm)) || !(api.supportsAlgorithm key.algorithm).decide then
    throw .unsupportedAlgorithm
  if !(api.keyOK key).decide then throw .invalidKey
  if !(api.httpOK key r).decide then throw .invalidSignature
  return ()

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3.1:
  11.3.3.1.  Covered Components

     The signature MUST cover the following derived components and header
     fields:

     *  @method: The HTTP request method ([RFC9421], Section 2.2.1)
     *  @authority: The target host ([RFC9421], Section 2.2.3)
     *  @path: The request path ([RFC9421], Section 2.2.6)
     *  signature-key: The Signature-Key header value

     On a request carrying a body to a PS or AS endpoint, or to any
     revocation endpoint Section 11.12, the signature MUST additionally
     cover:

     *  content-digest: The Content-Digest header value ([RFC9530])
     *  content-type: The Content-Type header value

     A resource declares any further components it requires through
     additional_signature_components Section 11.2.4.  Servers MAY require
     further covered components; the agent learns of them from server
     metadata or from an invalid_input error response that includes
     required_input.  See Appendix C.2.4.

     The following example shows a fully bound request carrying a session
     token.  Token and key values are placeholders.

     GET /api/documents HTTP/1.1
     Host: resource.example
     Authorization: AAuth session-token-placeholder
     Signature-Input: sig=("@method" "@authority" "@path"
         "authorization" "signature-key");created=1730217600
     Signature: sig=:BASE64URL-SIGNATURE-PLACEHOLDER:
     Signature-Key: sig=jwt;jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ.PLACEHOLDER.PLACEHOLDER"

draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
def validateHttpBody (api : Interface f) (r : Request f) : Except Error Unit :=
  if (api.bodyOK r).decide then .ok () else .error .invalidSignature

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3.1:
  11.3.3.1.  Covered Components

     The signature MUST cover the following derived components and header
     fields:

     *  @method: The HTTP request method ([RFC9421], Section 2.2.1)
     *  @authority: The target host ([RFC9421], Section 2.2.3)
     *  @path: The request path ([RFC9421], Section 2.2.6)
     *  signature-key: The Signature-Key header value

     On a request carrying a body to a PS or AS endpoint, or to any
     revocation endpoint Section 11.12, the signature MUST additionally
     cover:

     *  content-digest: The Content-Digest header value ([RFC9530])
     *  content-type: The Content-Type header value

     A resource declares any further components it requires through
     additional_signature_components Section 11.2.4.  Servers MAY require
     further covered components; the agent learns of them from server
     metadata or from an invalid_input error response that includes
     required_input.  See Appendix C.2.4.

     The following example shows a fully bound request carrying a session
     token.  Token and key values are placeholders.

     GET /api/documents HTTP/1.1
     Host: resource.example
     Authorization: AAuth session-token-placeholder
     Signature-Input: sig=("@method" "@authority" "@path"
         "authorization" "signature-key");created=1730217600
     Signature: sig=:BASE64URL-SIGNATURE-PLACEHOLDER:
     Signature-Key: sig=jwt;jwt="eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0Iiwia2lkIjoiYXAta2V5LTEifQ.PLACEHOLDER.PLACEHOLDER"

draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
def httpRequiredComponents (extra : List Component) (bodyCoverage : BodyCoverage) :
    List Component :=
  requiredComponents ++ extra ++
    (if bodyCoverage = .mandatory then [.contentDigest, .contentType] else [])

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.3:
  11.3.3.  Signing (Agent)

     The agent creates an HTTP Message Signature ([RFC9421]) on each
     request, including the Signature-Key, Signature-Input, and Signature
     headers.

draft-hardt-oauth-aauth-protocol-11 11.3.3.2:
  11.3.3.2.  Signature Parameters

     The Signature-Input header ([RFC9421], Section 4.1) MUST include:

     *  created: Signature creation timestamp as an Integer (Unix time).
        The agent MUST set this to the current time.

     Agents MUST NOT include the alg signature parameter, and verifiers
     MUST ignore it if present, per [RFC9421], Section 3.3.7; the
     algorithm is determined from the key Section 11.3.1.

     Agents SHOULD NOT include the keyid parameter ([RFC9421],
     Section 5.1).  If keyid is present for a label that also appears in
     Signature-Key, the two MUST identify the same key, and the verifier
     MUST take the key from Signature-Key.

draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.

draft-hardt-oauth-aauth-protocol-11 11.9.1:
  11.9.1.  Authentication Errors

     A 401 response from any AAuth endpoint uses the Signature-Error
     header as defined in ([I-D.hardt-httpbis-signature-key]).  The
     header, not the response body, is the machine-readable carrier;
     agents MUST NOT depend on the body for signature error handling.  A
     server returning unsupported_scheme SHOULD include Accept-Signature-
     Scheme, and one returning unsupported_algorithm SHOULD include
     Accept-Signature-Alg Section 11.3.4.

draft-hardt-oauth-aauth-protocol-11 11.3.4.2:
  11.3.4.2.  Freshness and Replay

     The created parameter is the primary replay defense: a captured
     signature becomes unusable once the validity window closes. expires
     is OPTIONAL; servers MUST honor it when present and MUST reject
     requests where expires is in the past.

     Within the validity window, a verifier MAY maintain a short-lived
     cache keyed by (signing-key-thumbprint, created, @method, @authority,
     @path) for the duration of the window, rejecting duplicate tuples.
     PSes and ASes are NOT required to maintain replay caches for resource
     tokens Section 6, which are consumed in a single token request.  This
     profile defines no nonce mechanism.

     A verifier that first sees a signed artifact after a delay, such as a
     batch pipeline or store-and-forward, uses the signed created as the
     signing-time anchor: it verifies that the presented token was valid
     at created, and applies its own policy for how much created-to-
     verification skew it accepts.  A replay cache at such a verifier MUST
     span the skew it accepts.
-/
def validateHttp (p : Profile) (api : Interface f) (now : Time) (r : Request f)
    (key : Key) (extra : List Component) (bodyCoverage : BodyCoverage) : Except Error Unit := do
  let some s := r.signature | throw .invalidSignature
  if !listFits p.limits.components s.covered then throw .invalidInput
  if !listFits p.limits.components extra then throw .invalidInput
  if ¬ covers s.covered (httpRequiredComponents extra bodyCoverage) then throw .invalidInput
  validateHttpProof p api now r key s
  if bodyCoverage == .mandatory || s.covered.contains .contentDigest then
    validateHttpBody api r
  else return ()

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.

draft-hardt-oauth-aauth-protocol-11 11.9.1:
  11.9.1.  Authentication Errors

     A 401 response from any AAuth endpoint uses the Signature-Error
     header as defined in ([I-D.hardt-httpbis-signature-key]).  The
     header, not the response body, is the machine-readable carrier;
     agents MUST NOT depend on the body for signature error handling.  A
     server returning unsupported_scheme SHOULD include Accept-Signature-
     Scheme, and one returning unsupported_algorithm SHOULD include
     Accept-Signature-Alg Section 11.3.4.
-/
def jwtKey (req : Request f) : Except Error (Jwt f) := do
  let some s := req.signature | throw .invalidSignature
  let .jwt token := s.key | throw .unsupportedScheme
  return token

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.3.4:
  11.3.4.  Verification (Server)

     When a server receives a signed request, it MUST perform the
     following steps.  Any failure MUST result in a 401 response with the
     appropriate Signature-Error header
     ([I-D.hardt-httpbis-signature-key]).

     1.  Extract the Signature, Signature-Input, and Signature-Key
         headers.  If any are missing, return invalid_signature.
     2.  Verify that the Signature-Input covers the required components
         Section 11.3.3.1 and any additional components the server
         requires.  If not, return invalid_input with required_input.
     3.  Verify the created parameter is present and within the server's
         signature validity window of the server's current time.  The
         default window is 60 seconds; servers MAY advertise a different
         window via metadata (signature_window in resource metadata).
         Return invalid_signature if created is older than the window, and
         clock_skew if it is further ahead of the server's clock than the
         window.  Servers and agents SHOULD synchronize their clocks using
         NTP ([RFC5905]).
     4.  Select the Signature-Key dictionary member for the label being
         verified and read its scheme.  If the scheme is not one the
         server implements, including any scheme this profile does not use
         Section 11.3.2 and any unregistered value, return
         unsupported_scheme with an Accept-Signature-Scheme header naming
         the schemes the server accepts.  A server MUST NOT fail in a
         scheme-specific or undefined manner on an unrecognized scheme.
     5.  Obtain the public key from the Signature-Key header according to
         the scheme ([I-D.hardt-httpbis-signature-key]).  Return
         invalid_key if the key cannot be parsed, unknown_key if the key
         is not found at the jwks_uri, invalid_jwt if a JWT scheme fails
         verification, expired_jwt if the JWT has expired, clock_skew if
         the server applies the OPTIONAL bound on iat Section 11.5.2 and
         the JWT's iat is further ahead of the server's clock than the
         validity window, revoked_jwt if the JWT verifies and is unexpired
         but the server holds a revocation for it Section 11.12, or
         issuer_missing / issuer_mismatch if the issuer's metadata
         document fails the checks in Section 11.2.

     6.  Determine the signature algorithm from the alg member of the
         obtained key Section 11.3.1.  Return unsupported_algorithm if alg
         is absent, is a polymorphic identifier, or names an algorithm or
         key type the server does not implement, and include an Accept-
         Signature-Alg header naming the algorithms the server accepts.
         Return invalid_key if the key's kty or crv disagrees with its
         alg.
     7.  Verify the HTTP Message Signature ([RFC9421]) using the obtained
         public key and determined algorithm.  Return invalid_signature if
         verification fails.

     An Accept-Signature-Alg header names exactly the algorithms the
     server accepts.  A server MAY omit either Accept-Signature-* header
     where enumerating what it accepts to an unauthenticated caller is
     judged a disclosure risk.

     This profile uses 401 for every signature failure, where the HTTP
     Signature Keys specification uses 400 for most of them
     Appendix C.2.5.  A 403 response denies access after the signature
     verified.  Per ([I-D.hardt-httpbis-signature-key]), such a response
     MUST NOT include a Signature-Error, Accept-Signature-Scheme, or
     Accept-Signature-Alg header.  This applies to the AAuth errors
     returned with 403 Section 11.9.3 and Section 11.9.4.

draft-hardt-oauth-aauth-protocol-11 11.9.1:
  11.9.1.  Authentication Errors

     A 401 response from any AAuth endpoint uses the Signature-Error
     header as defined in ([I-D.hardt-httpbis-signature-key]).  The
     header, not the response body, is the machine-readable carrier;
     agents MUST NOT depend on the body for signature error handling.  A
     server returning unsupported_scheme SHOULD include Accept-Signature-
     Scheme, and one returning unsupported_algorithm SHOULD include
     Accept-Signature-Alg Section 11.3.4.

draft-hardt-aauth-r3-00 11.1:
  11.1.  R3 Document Access Restriction

     A party fetching r3_uri MUST sign the request with an HTTP Message
     Signature as a server in its own right, under the jwks_uri scheme
     with id set to its issuer ([I-D.hardt-oauth-aauth-protocol], Keying
     Material).  The resource MUST verify the signature and MUST reject
     any request whose signer, identified by id, is not a party entitled
     to that document.  Two parties are:

     *  the AS named in the aud of a resource token carrying that r3_uri;
        and
     *  the PS named in the ps claim of that resource token: the issuer of
        the person token the resource verified before issuing it, or on a
        step-up or per-call challenge the ps of the auth token it verified
        ([I-D.hardt-oauth-aauth-protocol], Resource Token Structure).

     In three-party access these are the same party — aud is the PS.  In
     four-party access both fetch, and for different reasons: the AS reads
     operations to evaluate policy, the PS reads display to render consent
     Section 8.  Any other signer MUST be rejected.

     Agent opacity — the agent carries the hash of a document it cannot
     read — depends entirely on this restriction.  A resource that does
     not require the signature, or that accepts signatures from other
     keys, lets an agent follow the r3_uri in its resource token and read
     the document.  Implementations SHOULD verify the restriction during
     deployment testing.
-/
def checkServer (p : Profile) (api : Interface f) (now : Time) (req : Request f)
    (metadata : Metadata) (bodyCoverage : BodyCoverage) : Except Error Name := do
  let some s := req.signature | throw .invalidSignature
  let .server id dwk kid := s.key | throw .unsupportedScheme
  if dwk ≠ metadata then throw .unsupportedIssuer
  let some key := api.actorKey id dwk kid | throw .unsupportedIssuer
  validateHttp p api now req key [] bodyCoverage
  return id

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 9.4.1:
  9.4.1.  Auth Token Structure

     An auth token is a JWT with typ: aa-auth+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: The URL of the server that issued the auth token — an AS
        (four-party) or a PS (three-party)
     *  dwk: aauth-access.json when issued by an AS, aauth-person.json
        when issued by a PS
     *  cnf: jwk is the agent's public key
     *  exp: Auth tokens MUST NOT have a lifetime exceeding 1 hour, MUST
        NOT expire later than the agent token used to obtain them
        Section 7.9, and MUST NOT expire later than the presented_token of
        the token request Section 7.2 and Section 9.1.1 — a person token,
        which the PS capped at the mission's expires_at when mission_s256
        is present Section 7.1.2, or an auth token bounded the same way in
        its turn.  When the token request carried upstream_token
        Section 10.1.1, the auth token MUST NOT expire later than that
        token either.  A PS-issued auth token carrying mission_s256 MUST
        NOT expire later than the mission's expires_at Section 8.2.

     Required payload claims specific to auth tokens: - aud: The URL of
     the resource the agent is authorized to access. - ps: The person
     server the person is represented by.  Equal to iss when a PS issued
     the token.  An intermediary acting as an agent routes its downstream
     token request here Section 10.1.1. - sub: Directed user identifier,
     copied from the resource token.  An opaque string, unique within iss,
     that identifies the person.  The PS SHOULD derive a pairwise
     pseudonymous value per resource (aud), so different resources see
     different values for the same person Section 14.1.  An auth token
     carries no agent identifier and no delegation chain. cnf binds it to
     one key, and the resource enforces against sub and scope.

     Optional payload claims: - scope: Authorized scopes, as a space-
     separated string of scope values consistent with [RFC9068]
     Section 2.2.3 - account: The account the authorization is for, copied
     from the resource token Section 11.11. - mission_s256: Copied from
     the resource token when it carried one.  Present when the auth token
     was issued in the context of a mission. - tenant: Tenant identifier
     per OpenID Connect Enterprise Extensions 1.0 [OpenID.Enterprise],
     declaring the organization the person belongs to. (iss, tenant)
     identifies the organization.  It is not part of the person's
     identifier, which is (iss, sub).

     The auth token MAY include additional claims registered in the IANA
     JSON Web Token Claims Registry [RFC7519] or defined in OpenID Connect
     Core 1.0 [OpenID.Core] Section 5.1.

draft-hardt-oauth-aauth-protocol-11 7.1.2:
  7.1.2.  Person Token Structure

     A person token is a JWT with typ: aa-person+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: PS URL
     *  dwk: aauth-person.json
     *  cnf: jwk is the agent's public key
     *  exp: Person tokens MUST NOT have a lifetime exceeding 1 hour, and
        MUST NOT outlive the agent token presented when the token was
        requested, the upstream_token when the request carried one
        Section 10.1.1, or, when mission_s256 is present, the mission's
        expires_at Section 8.2.

     Required payload claims specific to person tokens:

     *  aud: The URL of the resource this token identifies the person to
     *  sub: Directed user identifier, with the same value the PS uses in
        the sub claim of auth tokens it issues for this aud Section 9.4.1

     Optional payload claims:

     *  mission_s256: The mission the agent is operating under Section 8,
        when the request named one.  The base64url-encoded SHA-256 hash of
        the approved mission JSON, without padding.
     *  tenant: Tenant identifier per OpenID Connect Enterprise Extensions
        1.0 [OpenID.Enterprise], declaring the organization the person
        belongs to.  It lets a resource apply organizational policy before
        it issues anything Section 13.10.  It is not part of the
        identifier; see Section 14.1.

     {
       "typ": "aa-person+jwt",
       "alg": "Ed25519",
       "kid": "ps-key-1"
     }

     {
       "iss": "https://ps.example",
       "dwk": "aauth-person.json",
       "aud": "https://resource.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "jti": "pt-3ab910",
       "iat": 1730217600,
       "exp": 1730221200
     }

     A person token MUST NOT contain scope or account.
-/
def expiresAt (issued : Time) (seconds : Nat) : Time :=
  UInt64.ofNat (min (issued.toNat + seconds) (2 ^ 64 - 1))

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
def stamped (stamp : Stamp) (kind : TokenKind) (metadata : Metadata)
    (issuer : Name) (exp : Time) : Common :=
  ⟨kind, metadata, .ed25519, stamp.kid, issuer, stamp.jti, stamp.now, exp⟩

/- States no RFC rule: an operation set is within the model's capacity bound. -/
def setBound (p : Profile) (ops : OperationSet) : Prop :=
  ops.operations.length ≤ p.limits.operations

instance (p : Profile) (ops : OperationSet) : Decidable (setBound p ops) :=
  decidable_of_iff (listFits p.limits.operations ops.operations = true) (list_fits_exact _ _)

/- States no RFC rule: a grant is within the model's capacity bound. -/
def grantBound (p : Profile) (g : Grant) : Prop :=
  setBound p g.granted ∧ (g.perCall.map (fun s => decide (setBound p s))).getD true = true

instance (p : Profile) (g : Grant) : Decidable (grantBound p g) := by
  unfold grantBound
  infer_instance

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9:
  9.  Auth Token Extensions

     R3 extends the auth token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-auth+jwt) with
     claims for audit provenance and vocabulary-based grants.  The
     resource can enforce authorization directly from these claims.

     The base claims are those of Auth Token Structure in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) and are not restated here.  The
     issuer is the AS in four-party access and the PS in three-party
     access Section 8.  An auth token carries no agent identifier; cnf
     binds it to one key, and the resource enforces against sub and the R3
     claims below.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI of the R3
     document that was in effect at approval time. - *r3_s256* (REQUIRED
     for R3): The SHA-256 hash of that R3 document. - *r3_granted*
     (REQUIRED for R3): Operations the issuer fully authorized.  The
     resource serves these immediately. - *r3_per_call* (OPTIONAL):
     Operations authorized in principle but requiring per-call approval
     based on the specific parameters the agent provides.

     {
       "typ": "aa-auth+jwt",
       "alg": "Ed25519",
       "kid": "as-key-1"
     }

     {
       "iss": "https://as.example.com",
       "dwk": "aauth-access.json",
       "aud": "https://calendar.example.com",
       "jti": "at-9d4c1e",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "r3_granted": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "list_calendar_events" },
           { "tool": "modify_calendar_event" }
         ]
       },
       "r3_per_call": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "create_calendar_event" }
         ]
       },
       "iat": 1741824000,
       "exp": 1741824900
     }

     *r3_uri* and *r3_s256* provide audit provenance: a permanent,
     verifiable record of which R3 document was in effect at approval
     time.  The issuer can verify the R3 document by fetching r3_uri and
     checking r3_s256.

     *r3_granted* and *r3_per_call* use the same vocabulary-specific
     operation format as the R3 document's operations field and the
     agent's r3_operations request:

     *  *vocabulary* (REQUIRED).  The vocabulary URI.
     *  *operations* (REQUIRED).  An array of operations using the
        vocabulary-specific structure.  The issuer MAY narrow the grant to
        fewer operations than defined in the R3 document.

     The distinction: r3_granted operations are fully authorized and the
     resource serves them. r3_per_call operations require the resource to
     challenge when the agent actually calls.  On the challenge the
     resource builds a *per-call proposal* Section 10 — a content-
     addressed document carrying the specific parameters of the call — and
     the issuer evaluates those concrete parameters before issuing a per-
     call auth token.

draft-hardt-aauth-r3-00 9.1:
  9.1.  Resource Enforcement

     The resource matches each incoming API call against the auth token
     claims:

     1.  *Match in r3_granted*: serve the request.
     2.  *Match in r3_per_call*: build a per-call proposal Section 10 and
         return AAuth-Requirement with a resource token referencing it.
         The issuer evaluates the specific call against the proposed
         parameters.
     3.  *No match*: reject the request.

     No token introspection or R3 document fetch is needed at enforcement
     time.  The resource uses the vocabulary it already understands.

     When r3_operations was not used (the agent received the resource
     token in a challenge rather than from the authorization endpoint),
     the issuer populates r3_granted and r3_per_call based on the
     operations defined in the R3 document and its own policy.  The issuer
     decides which operations to grant outright and which to make per-
     call.

draft-hardt-aauth-r3-00 11.5:
  11.5.  Operation Access Annotations Are Not Authorization

     An operation access annotation Section 5 is published in a document
     any agent can fetch, and it is a statement of expectation, not a
     grant.  A resource MUST NOT treat the presence of an annotation as
     evidence of anything about the caller, and MUST enforce every request
     against the credential actually presented and the claims it carries.
     An agent that has read an annotation has learned only what the
     resource expects to ask for.

     The converse also holds.  Annotations reveal which of a resource's
     operations are gated and which are metered.  That is the information
     the mechanism exists to publish, and a resource unwilling to disclose
     its authorization posture per operation omits the annotations and
     challenges at runtime instead.

draft-hardt-aauth-r3-00 11.6:
  11.6.  Grant Enforcement

     Resources MUST enforce r3_granted and r3_per_call claims in auth
     tokens.  Operations in r3_granted define fully authorized access.
     Operations in r3_per_call MUST trigger an AAuth-Requirement before
     being served.  The resource MUST reject API calls that do not match
     an operation in either claim.
-/
def approvedOperation (g : Grant) (op : Operation) : Prop := g.granted.matches op
/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9:
  9.  Auth Token Extensions

     R3 extends the auth token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-auth+jwt) with
     claims for audit provenance and vocabulary-based grants.  The
     resource can enforce authorization directly from these claims.

     The base claims are those of Auth Token Structure in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) and are not restated here.  The
     issuer is the AS in four-party access and the PS in three-party
     access Section 8.  An auth token carries no agent identifier; cnf
     binds it to one key, and the resource enforces against sub and the R3
     claims below.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI of the R3
     document that was in effect at approval time. - *r3_s256* (REQUIRED
     for R3): The SHA-256 hash of that R3 document. - *r3_granted*
     (REQUIRED for R3): Operations the issuer fully authorized.  The
     resource serves these immediately. - *r3_per_call* (OPTIONAL):
     Operations authorized in principle but requiring per-call approval
     based on the specific parameters the agent provides.

     {
       "typ": "aa-auth+jwt",
       "alg": "Ed25519",
       "kid": "as-key-1"
     }

     {
       "iss": "https://as.example.com",
       "dwk": "aauth-access.json",
       "aud": "https://calendar.example.com",
       "jti": "at-9d4c1e",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "r3_granted": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "list_calendar_events" },
           { "tool": "modify_calendar_event" }
         ]
       },
       "r3_per_call": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "create_calendar_event" }
         ]
       },
       "iat": 1741824000,
       "exp": 1741824900
     }

     *r3_uri* and *r3_s256* provide audit provenance: a permanent,
     verifiable record of which R3 document was in effect at approval
     time.  The issuer can verify the R3 document by fetching r3_uri and
     checking r3_s256.

     *r3_granted* and *r3_per_call* use the same vocabulary-specific
     operation format as the R3 document's operations field and the
     agent's r3_operations request:

     *  *vocabulary* (REQUIRED).  The vocabulary URI.
     *  *operations* (REQUIRED).  An array of operations using the
        vocabulary-specific structure.  The issuer MAY narrow the grant to
        fewer operations than defined in the R3 document.

     The distinction: r3_granted operations are fully authorized and the
     resource serves them. r3_per_call operations require the resource to
     challenge when the agent actually calls.  On the challenge the
     resource builds a *per-call proposal* Section 10 — a content-
     addressed document carrying the specific parameters of the call — and
     the issuer evaluates those concrete parameters before issuing a per-
     call auth token.

draft-hardt-aauth-r3-00 9.1:
  9.1.  Resource Enforcement

     The resource matches each incoming API call against the auth token
     claims:

     1.  *Match in r3_granted*: serve the request.
     2.  *Match in r3_per_call*: build a per-call proposal Section 10 and
         return AAuth-Requirement with a resource token referencing it.
         The issuer evaluates the specific call against the proposed
         parameters.
     3.  *No match*: reject the request.

     No token introspection or R3 document fetch is needed at enforcement
     time.  The resource uses the vocabulary it already understands.

     When r3_operations was not used (the agent received the resource
     token in a challenge rather than from the authorization endpoint),
     the issuer populates r3_granted and r3_per_call based on the
     operations defined in the R3 document and its own policy.  The issuer
     decides which operations to grant outright and which to make per-
     call.

draft-hardt-aauth-r3-00 11.5:
  11.5.  Operation Access Annotations Are Not Authorization

     An operation access annotation Section 5 is published in a document
     any agent can fetch, and it is a statement of expectation, not a
     grant.  A resource MUST NOT treat the presence of an annotation as
     evidence of anything about the caller, and MUST enforce every request
     against the credential actually presented and the claims it carries.
     An agent that has read an annotation has learned only what the
     resource expects to ask for.

     The converse also holds.  Annotations reveal which of a resource's
     operations are gated and which are metered.  That is the information
     the mechanism exists to publish, and a resource unwilling to disclose
     its authorization posture per operation omits the annotations and
     challenges at runtime instead.

draft-hardt-aauth-r3-00 11.6:
  11.6.  Grant Enforcement

     Resources MUST enforce r3_granted and r3_per_call claims in auth
     tokens.  Operations in r3_granted define fully authorized access.
     Operations in r3_per_call MUST trigger an AAuth-Requirement before
     being served.  The resource MUST reject API calls that do not match
     an operation in either claim.
-/
def perCallOperation (g : Grant) (op : Operation) : Prop :=
  (g.perCall.map (fun s => decide (s.matches op))).getD false = true

instance (g : Grant) (op : Operation) : Decidable (approvedOperation g op) := by
  unfold approvedOperation
  infer_instance

instance (g : Grant) (op : Operation) : Decidable (perCallOperation g op) := by
  unfold perCallOperation
  infer_instance

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9:
  9.  Auth Token Extensions

     R3 extends the auth token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-auth+jwt) with
     claims for audit provenance and vocabulary-based grants.  The
     resource can enforce authorization directly from these claims.

     The base claims are those of Auth Token Structure in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) and are not restated here.  The
     issuer is the AS in four-party access and the PS in three-party
     access Section 8.  An auth token carries no agent identifier; cnf
     binds it to one key, and the resource enforces against sub and the R3
     claims below.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI of the R3
     document that was in effect at approval time. - *r3_s256* (REQUIRED
     for R3): The SHA-256 hash of that R3 document. - *r3_granted*
     (REQUIRED for R3): Operations the issuer fully authorized.  The
     resource serves these immediately. - *r3_per_call* (OPTIONAL):
     Operations authorized in principle but requiring per-call approval
     based on the specific parameters the agent provides.

     {
       "typ": "aa-auth+jwt",
       "alg": "Ed25519",
       "kid": "as-key-1"
     }

     {
       "iss": "https://as.example.com",
       "dwk": "aauth-access.json",
       "aud": "https://calendar.example.com",
       "jti": "at-9d4c1e",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "r3_granted": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "list_calendar_events" },
           { "tool": "modify_calendar_event" }
         ]
       },
       "r3_per_call": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "create_calendar_event" }
         ]
       },
       "iat": 1741824000,
       "exp": 1741824900
     }

     *r3_uri* and *r3_s256* provide audit provenance: a permanent,
     verifiable record of which R3 document was in effect at approval
     time.  The issuer can verify the R3 document by fetching r3_uri and
     checking r3_s256.

     *r3_granted* and *r3_per_call* use the same vocabulary-specific
     operation format as the R3 document's operations field and the
     agent's r3_operations request:

     *  *vocabulary* (REQUIRED).  The vocabulary URI.
     *  *operations* (REQUIRED).  An array of operations using the
        vocabulary-specific structure.  The issuer MAY narrow the grant to
        fewer operations than defined in the R3 document.

     The distinction: r3_granted operations are fully authorized and the
     resource serves them. r3_per_call operations require the resource to
     challenge when the agent actually calls.  On the challenge the
     resource builds a *per-call proposal* Section 10 — a content-
     addressed document carrying the specific parameters of the call — and
     the issuer evaluates those concrete parameters before issuing a per-
     call auth token.

draft-hardt-aauth-r3-00 9.1:
  9.1.  Resource Enforcement

     The resource matches each incoming API call against the auth token
     claims:

     1.  *Match in r3_granted*: serve the request.
     2.  *Match in r3_per_call*: build a per-call proposal Section 10 and
         return AAuth-Requirement with a resource token referencing it.
         The issuer evaluates the specific call against the proposed
         parameters.
     3.  *No match*: reject the request.

     No token introspection or R3 document fetch is needed at enforcement
     time.  The resource uses the vocabulary it already understands.

     When r3_operations was not used (the agent received the resource
     token in a challenge rather than from the authorization endpoint),
     the issuer populates r3_granted and r3_per_call based on the
     operations defined in the R3 document and its own policy.  The issuer
     decides which operations to grant outright and which to make per-
     call.
-/
def narrows (granted source : OperationSet) : Bool :=
  granted.vocabulary == source.vocabulary && granted.operations.all source.operations.contains

end AAuth
