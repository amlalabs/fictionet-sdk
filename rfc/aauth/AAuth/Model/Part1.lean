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


end AAuth
