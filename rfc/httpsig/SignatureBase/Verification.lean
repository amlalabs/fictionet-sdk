module

public import SignatureBase

@[expose] public section

/-! RFC 9421 §3.2 (verifying a signature), §3.2.1 (application requirements),
§3.3 (signature algorithms) and §6.2 (the algorithm registry).

The key store, the application's requirements and the cryptographic
primitives of other standards are parameters. Everything RFC 9421 itself
fixes is stated here: the order of the steps, the failures, the agreement of
algorithms named in more than one place, and how each registered algorithm
maps onto its primitive. -/

namespace SignatureBase

/- RFC text (verbatim):
RFC 9421 6.2.2:
  6.2.2.  Initial Contents

     The table below contains the initial contents of the "HTTP Signature
     Algorithms" registry.

      +===================+===================+========+===============+
      | Algorithm Name    | Description       | Status | Reference     |
      +===================+===================+========+===============+
      | rsa-pss-sha512    | RSASSA-PSS using  | Active | Section 3.3.1 |
      |                   | SHA-512           |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+
      | rsa-v1_5-sha256   | RSASSA-PKCS1-v1_5 | Active | Section 3.3.2 |
      |                   | using SHA-256     |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+
      | hmac-sha256       | HMAC using        | Active | Section 3.3.3 |
      |                   | SHA-256           |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+
      | ecdsa-p256-sha256 | ECDSA using curve | Active | Section 3.3.4 |
      |                   | P-256 DSS and     |        | of RFC 9421   |
      |                   | SHA-256           |        |               |
      +-------------------+-------------------+--------+---------------+
      | ecdsa-p384-sha384 | ECDSA using curve | Active | Section 3.3.5 |
      |                   | P-384 DSS and     |        | of RFC 9421   |
      |                   | SHA-384           |        |               |
      +-------------------+-------------------+--------+---------------+
      | ed25519           | EdDSA using curve | Active | Section 3.3.6 |
      |                   | edwards25519      |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+

          Table 2: Initial Contents of the HTTP Signature Algorithms
                                   Registry
-/
/-- RFC 9421 §6.2.2, the initial contents of the "HTTP Signature Algorithms"
    registry. -/
inductive RegisteredAlgorithm where
  | rsaPssSha512 | rsaV15Sha256 | hmacSha256 | ecdsaP256Sha256 | ecdsaP384Sha384 | ed25519
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9421 6.2.2:
  6.2.2.  Initial Contents

     The table below contains the initial contents of the "HTTP Signature
     Algorithms" registry.

      +===================+===================+========+===============+
      | Algorithm Name    | Description       | Status | Reference     |
      +===================+===================+========+===============+
      | rsa-pss-sha512    | RSASSA-PSS using  | Active | Section 3.3.1 |
      |                   | SHA-512           |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+
      | rsa-v1_5-sha256   | RSASSA-PKCS1-v1_5 | Active | Section 3.3.2 |
      |                   | using SHA-256     |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+
      | hmac-sha256       | HMAC using        | Active | Section 3.3.3 |
      |                   | SHA-256           |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+
      | ecdsa-p256-sha256 | ECDSA using curve | Active | Section 3.3.4 |
      |                   | P-256 DSS and     |        | of RFC 9421   |
      |                   | SHA-256           |        |               |
      +-------------------+-------------------+--------+---------------+
      | ecdsa-p384-sha384 | ECDSA using curve | Active | Section 3.3.5 |
      |                   | P-384 DSS and     |        | of RFC 9421   |
      |                   | SHA-384           |        |               |
      +-------------------+-------------------+--------+---------------+
      | ed25519           | EdDSA using curve | Active | Section 3.3.6 |
      |                   | edwards25519      |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+

          Table 2: Initial Contents of the HTTP Signature Algorithms
                                   Registry
-/
def RegisteredAlgorithm.name : RegisteredAlgorithm → String
  | .rsaPssSha512 => "rsa-pss-sha512"
  | .rsaV15Sha256 => "rsa-v1_5-sha256"
  | .hmacSha256 => "hmac-sha256"
  | .ecdsaP256Sha256 => "ecdsa-p256-sha256"
  | .ecdsaP384Sha384 => "ecdsa-p384-sha384"
  | .ed25519 => "ed25519"

/- RFC text (verbatim):
RFC 9421 6.2.2:
  6.2.2.  Initial Contents

     The table below contains the initial contents of the "HTTP Signature
     Algorithms" registry.

      +===================+===================+========+===============+
      | Algorithm Name    | Description       | Status | Reference     |
      +===================+===================+========+===============+
      | rsa-pss-sha512    | RSASSA-PSS using  | Active | Section 3.3.1 |
      |                   | SHA-512           |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+
      | rsa-v1_5-sha256   | RSASSA-PKCS1-v1_5 | Active | Section 3.3.2 |
      |                   | using SHA-256     |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+
      | hmac-sha256       | HMAC using        | Active | Section 3.3.3 |
      |                   | SHA-256           |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+
      | ecdsa-p256-sha256 | ECDSA using curve | Active | Section 3.3.4 |
      |                   | P-256 DSS and     |        | of RFC 9421   |
      |                   | SHA-256           |        |               |
      +-------------------+-------------------+--------+---------------+
      | ecdsa-p384-sha384 | ECDSA using curve | Active | Section 3.3.5 |
      |                   | P-384 DSS and     |        | of RFC 9421   |
      |                   | SHA-384           |        |               |
      +-------------------+-------------------+--------+---------------+
      | ed25519           | EdDSA using curve | Active | Section 3.3.6 |
      |                   | edwards25519      |        | of RFC 9421   |
      +-------------------+-------------------+--------+---------------+

          Table 2: Initial Contents of the HTTP Signature Algorithms
                                   Registry
-/
def RegisteredAlgorithm.all : List RegisteredAlgorithm :=
  [.rsaPssSha512, .rsaV15Sha256, .hmacSha256, .ecdsaP256Sha256, .ecdsaP384Sha384, .ed25519]

/- RFC text (verbatim):
RFC 9421 6.2:
  6.2.  HTTP Signature Algorithms Registry

     This document defines HTTP signature algorithms, for which IANA has
     created and now maintains a new registry titled "HTTP Signature
     Algorithms".  Initial values for this registry are given in
     Section 6.2.2.  Future assignments and modifications to existing
     assignments are to be made through the Specification Required
     registration policy [RFC8126].

     The algorithms listed in this registry identify some possible
     cryptographic algorithms for applications to use with this
     specification, but the entries neither represent an exhaustive list
     of possible algorithms nor indicate fitness for purpose with any
     particular application of this specification.  An application is free
     to implement any algorithm that suits its needs, provided the signer
     and verifier can agree to the parameters of that algorithm in a
     secure and deterministic fashion.  When an application needs to
     signal the use of a particular algorithm at runtime using the alg
     signature parameter, this registry provides a mapping between the
     value of that parameter and a particular algorithm.  However, the use
     of the alg parameter needs to be treated with caution to avoid
     various forms of algorithm confusion and substitution attacks, as
     discussed in Section 7.

     The Status value should reflect standardization status and the broad
     opinion of relevant interest groups such as the IETF or security-
     related Standards Development Organizations (SDOs).  When an
     algorithm is first registered, the designated expert (DE) should set
     the Status field to "Active" if there is consensus for the algorithm
     to be generally recommended as secure or "Provisional" if the
     algorithm has not reached that consensus, e.g., for an experimental
     algorithm.  A status of "Provisional" does not mean that the
     algorithm is known to be insecure but instead indicates that the
     algorithm has not reached consensus regarding its properties.  If at
     a future time the algorithm as registered is found to have flaws, the
     registry entry can be updated and the algorithm can be marked as
     "Deprecated" to indicate that the algorithm has been found to have
     problems.  This status does not preclude an application from using a
     particular algorithm; rather, it serves to provide a warning
     regarding possible known issues with an algorithm that need to be
     considered by the application.  The DE can further ensure that the
     registration includes an explanation and reference for the Status
     value; this is particularly important for deprecated algorithms.

     The DE is expected to do the following:

     *  Ensure that the algorithms referenced by a registered algorithm
        identifier are fully defined with all parameters (e.g., salt,
        hash, required key length) fixed by the defining text.

     *  Ensure that the algorithm definition fully specifies the HTTP_SIGN
        and HTTP_VERIFY primitive functions, including how all defined
        inputs and outputs map to the underlying cryptographic algorithm.

     *  Reject any registrations that are aliases of existing
        registrations.

     *  Ensure that all registrations follow the template presented in
        Section 6.2.1; this includes ensuring that the length of the name
        is not excessive while still being unique and recognizable.

     This specification creates algorithm identifiers by including major
     parameters in the identifier String in order to make the algorithm
     name unique and recognizable by developers.  However, algorithm
     identifiers in this registry are to be interpreted as whole String
     values and not as a combination of parts.  That is to say, it is
     expected that implementors understand rsa-pss-sha512 as referring to
     one specific algorithm with its hash, mask, and salt values set as
     defined in the defining text that establishes the identifier in
     question.  Implementors do not parse out the rsa, pss, and sha512
     portions of the identifier to determine parameters of the signing
     algorithm from the String, and the registration of one combination of
     parameters does not imply the registration of other combinations.

RFC 9421 3.3:
  3.3.  Signature Algorithms

     An HTTP message signature MUST use a cryptographic digital signature
     or MAC method that is appropriate for the key material, environment,
     and needs of the signer and verifier.  This specification does not
     strictly limit the available signature algorithms, and any signature
     algorithm that meets these basic requirements MAY be used by an
     application of HTTP message signatures.

     For each signing method, HTTP_SIGN takes as its input the signature
     base defined in Section 2.5 as a byte array (M) and the signing key
     material (Ks), and outputs the resultant signature as a byte array
     (S):

     HTTP_SIGN (M, Ks)  ->  S

     For each verification method, HTTP_VERIFY takes as its input the
     regenerated signature base defined in Section 2.5 as a byte array
     (M), the verification key material (Kv), and the presented signature
     to be verified as a byte array (S), and outputs the verification
     result (V) as a Boolean:

     HTTP_VERIFY (M, Kv, S) -> V

     The following sections contain several common signature algorithms
     and demonstrate how these cryptographic primitives map to the
     HTTP_SIGN and HTTP_VERIFY definitions above.  Which method to use can
     be communicated through the explicit algorithm (alg) signature
     parameter (Section 2.3), by reference to the key material, or through
     mutual agreement between the signer and verifier.  Signature
     algorithms selected using the alg parameter MUST use values from the
     "HTTP Signature Algorithms" registry (Section 6.2).
-/
/-- RFC 9421 §6.2: "algorithm identifiers in this registry are to be
    interpreted as whole String values and not as a combination of parts". -/
def initialRegistry (name : String) : Option RegisteredAlgorithm :=
  RegisteredAlgorithm.all.find? fun algorithm => algorithm.name == name

/- RFC text (verbatim):
RFC 9421 3.3.1:
  3.3.1.  RSASSA-PSS Using SHA-512

     To sign using this algorithm, the signer applies the RSASSA-PSS-SIGN
     (K, M) function defined in [RFC8017] with the signer's private
     signing key (K) and the signature base (M) (Section 2.5).  The mask
     generation function is MGF1 as specified in [RFC8017] with a hash
     function of SHA-512 [RFC6234].  The salt length (sLen) is 64 bytes.
     The hash function (Hash) SHA-512 [RFC6234] is applied to the
     signature base to create the digest content to which the digital
     signature is applied.  The resulting signed content byte array (S) is
     the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the RSASSA-PSS-
     VERIFY ((n, e), M, S) function [RFC8017] using the public key portion
     of the verification key material (n, e) and the signature base (M)
     recreated as described in Section 3.2.  The mask generation function
     is MGF1 as specified in [RFC8017] with a hash function of SHA-512
     [RFC6234].  The salt length (sLen) is 64 bytes.  The hash function
     (Hash) SHA-512 [RFC6234] is applied to the signature base to create
     the digest content to which the verification function is applied.
     The verifier extracts the HTTP message signature to be verified (S)
     as described in Section 3.2.  The results of the verification
     function indicate whether the signature presented is valid.

     Note that the output of the RSASSA-PSS algorithm is non-
     deterministic; therefore, it is not correct to recalculate a new
     signature on the signature base and compare the results to an
     existing signature.  Instead, the verification algorithm defined here
     needs to be used.  See Section 7.3.5.

     The use of this algorithm can be indicated at runtime using the rsa-
     pss-sha512 value for the alg signature parameter.

RFC 9421 3.3.2:
  3.3.2.  RSASSA-PKCS1-v1_5 Using SHA-256

     To sign using this algorithm, the signer applies the RSASSA-
     PKCS1-V1_5-SIGN (K, M) function defined in [RFC8017] with the
     signer's private signing key (K) and the signature base (M)
     (Section 2.5).  The hash SHA-256 [RFC6234] is applied to the
     signature base to create the digest content to which the digital
     signature is applied.  The resulting signed content byte array (S) is
     the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the RSASSA-
     PKCS1-V1_5-VERIFY ((n, e), M, S) function [RFC8017] using the public
     key portion of the verification key material (n, e) and the signature
     base (M) recreated as described in Section 3.2.  The hash function
     SHA-256 [RFC6234] is applied to the signature base to create the
     digest content to which the verification function is applied.  The
     verifier extracts the HTTP message signature to be verified (S) as
     described in Section 3.2.  The results of the verification function
     indicate whether the signature presented is valid.

     The use of this algorithm can be indicated at runtime using the rsa-
     v1_5-sha256 value for the alg signature parameter.

RFC 9421 3.3.3:
  3.3.3.  HMAC Using SHA-256

     To sign and verify using this algorithm, the signer applies the HMAC
     function [RFC2104] with the shared signing key (K) and the signature
     base (text) (Section 2.5).  The hash function SHA-256 [RFC6234] is
     applied to the signature base to create the digest content to which
     the HMAC is applied, giving the signature result.

     For signing, the resulting value is the HTTP message signature output
     used in Section 3.1.

     For verification, the verifier extracts the HTTP message signature to
     be verified (S) as described in Section 3.2.  The output of the HMAC
     function is compared bytewise to the value of the HTTP message
     signature, and the results of the comparison determine the validity
     of the signature presented.

     The use of this algorithm can be indicated at runtime using the hmac-
     sha256 value for the alg signature parameter.

RFC 9421 3.3.4:
  3.3.4.  ECDSA Using Curve P-256 DSS and SHA-256

     To sign using this algorithm, the signer applies the ECDSA signature
     algorithm defined in [FIPS186-5] using curve P-256 with the signer's
     private signing key and the signature base (Section 2.5).  The hash
     SHA-256 [RFC6234] is applied to the signature base to create the
     digest content to which the digital signature is applied (M).  The
     signature algorithm returns two integer values: r and s.  These are
     both encoded as big-endian unsigned integers, zero-padded to 32
     octets each.  These encoded values are concatenated into a single
     64-octet array consisting of the encoded value of r followed by the
     encoded value of s.  The resulting concatenation of (r, s) is a byte
     array of the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the ECDSA
     signature algorithm defined in [FIPS186-5] using the public key
     portion of the verification key material and the signature base
     recreated as described in Section 3.2.  The hash function SHA-256
     [RFC6234] is applied to the signature base to create the digest
     content to which the signature verification function is applied (M).
     The verifier extracts the HTTP message signature to be verified (S)
     as described in Section 3.2.  This value is a 64-octet array
     consisting of the encoded values of r and s concatenated in order.
     These are both encoded as big-endian unsigned integers, zero-padded
     to 32 octets each.  The resulting signature value (r, s) is used as
     input to the signature verification function.  The results of the
     verification function indicate whether the signature presented is
     valid.

     Note that the output of ECDSA signature algorithms is non-
     deterministic; therefore, it is not correct to recalculate a new
     signature on the signature base and compare the results to an
     existing signature.  Instead, the verification algorithm defined here
     needs to be used.  See Section 7.3.5.

     The use of this algorithm can be indicated at runtime using the
     ecdsa-p256-sha256 value for the alg signature parameter.

RFC 9421 3.3.5:
  3.3.5.  ECDSA Using Curve P-384 DSS and SHA-384

     To sign using this algorithm, the signer applies the ECDSA signature
     algorithm defined in [FIPS186-5] using curve P-384 with the signer's
     private signing key and the signature base (Section 2.5).  The hash
     SHA-384 [RFC6234] is applied to the signature base to create the
     digest content to which the digital signature is applied (M).  The
     signature algorithm returns two integer values: r and s.  These are
     both encoded as big-endian unsigned integers, zero-padded to 48
     octets each.  These encoded values are concatenated into a single
     96-octet array consisting of the encoded value of r followed by the
     encoded value of s.  The resulting concatenation of (r, s) is a byte
     array of the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the ECDSA
     signature algorithm defined in [FIPS186-5] using the public key
     portion of the verification key material and the signature base
     recreated as described in Section 3.2.  The hash function SHA-384
     [RFC6234] is applied to the signature base to create the digest
     content to which the signature verification function is applied (M).
     The verifier extracts the HTTP message signature to be verified (S)
     as described in Section 3.2.  This value is a 96-octet array
     consisting of the encoded values of r and s concatenated in order.
     These are both encoded as big-endian unsigned integers, zero-padded
     to 48 octets each.  The resulting signature value (r, s) is used as
     input to the signature verification function.  The results of the
     verification function indicate whether the signature presented is
     valid.

     Note that the output of ECDSA signature algorithms is non-
     deterministic; therefore, it is not correct to recalculate a new
     signature on the signature base and compare the results to an
     existing signature.  Instead, the verification algorithm defined here
     needs to be used.  See Section 7.3.5.

     The use of this algorithm can be indicated at runtime using the
     ecdsa-p384-sha384 value for the alg signature parameter.

RFC 9421 3.3.6:
  3.3.6.  EdDSA Using Curve edwards25519

     To sign using this algorithm, the signer applies the Ed25519
     algorithm defined in Section 5.1.6 of [RFC8032] with the signer's
     private signing key and the signature base (Section 2.5).  The
     signature base is taken as the input message (M) with no prehash
     function.  The signature is a 64-octet concatenation of R and S as
     specified in Section 5.1.6 of [RFC8032], and this is taken as a byte
     array for the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the signer applies the Ed25519
     algorithm defined in Section 5.1.7 of [RFC8032] using the public key
     portion of the verification key material (A) and the signature base
     recreated as described in Section 3.2.  The signature base is taken
     as the input message (M) with no prehash function.  The signature to
     be verified is processed as the 64-octet concatenation of R and S as
     specified in Section 5.1.7 of [RFC8032].  The results of the
     verification function indicate whether the signature presented is
     valid.

     The use of this algorithm can be indicated at runtime using the
     ed25519 value for the alg signature parameter.
-/
/-- The verification primitives of the standards RFC 9421 §§3.3.1–3.3.6 cite,
    each with the parameters the section fixes. -/
structure Primitives (Key : Type) where
  /-- RSASSA-PSS-VERIFY ((n, e), M, S) of RFC 8017, MGF1 with SHA-512, hash
      SHA-512, salt length 64 octets (§3.3.1). -/
  rsassaPssSha512 : Key → List UInt8 → List UInt8 → Bool
  /-- RSASSA-PKCS1-V1_5-VERIFY ((n, e), M, S) of RFC 8017 with SHA-256 (§3.3.2). -/
  rsassaPkcs1Sha256 : Key → List UInt8 → List UInt8 → Bool
  /-- HMAC of RFC 2104 with SHA-256 over the text (§3.3.3). -/
  hmacSha256 : Key → List UInt8 → List UInt8
  /-- ECDSA verification of FIPS 186-5 on curve P-256 with SHA-256, given the
      integers r and s (§3.3.4). -/
  ecdsaP256Sha256 : Key → List UInt8 → Nat → Nat → Bool
  /-- ECDSA verification of FIPS 186-5 on curve P-384 with SHA-384 (§3.3.5). -/
  ecdsaP384Sha384 : Key → List UInt8 → Nat → Nat → Bool
  /-- Ed25519 verification of RFC 8032 §5.1.7, no prehash, on the 64-octet
      concatenation of R and S (§3.3.6). -/
  ed25519 : Key → List UInt8 → List UInt8 → Bool

/- RFC text (verbatim):
RFC 9421 3.3.4:
  3.3.4.  ECDSA Using Curve P-256 DSS and SHA-256

     To sign using this algorithm, the signer applies the ECDSA signature
     algorithm defined in [FIPS186-5] using curve P-256 with the signer's
     private signing key and the signature base (Section 2.5).  The hash
     SHA-256 [RFC6234] is applied to the signature base to create the
     digest content to which the digital signature is applied (M).  The
     signature algorithm returns two integer values: r and s.  These are
     both encoded as big-endian unsigned integers, zero-padded to 32
     octets each.  These encoded values are concatenated into a single
     64-octet array consisting of the encoded value of r followed by the
     encoded value of s.  The resulting concatenation of (r, s) is a byte
     array of the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the ECDSA
     signature algorithm defined in [FIPS186-5] using the public key
     portion of the verification key material and the signature base
     recreated as described in Section 3.2.  The hash function SHA-256
     [RFC6234] is applied to the signature base to create the digest
     content to which the signature verification function is applied (M).
     The verifier extracts the HTTP message signature to be verified (S)
     as described in Section 3.2.  This value is a 64-octet array
     consisting of the encoded values of r and s concatenated in order.
     These are both encoded as big-endian unsigned integers, zero-padded
     to 32 octets each.  The resulting signature value (r, s) is used as
     input to the signature verification function.  The results of the
     verification function indicate whether the signature presented is
     valid.

     Note that the output of ECDSA signature algorithms is non-
     deterministic; therefore, it is not correct to recalculate a new
     signature on the signature base and compare the results to an
     existing signature.  Instead, the verification algorithm defined here
     needs to be used.  See Section 7.3.5.

     The use of this algorithm can be indicated at runtime using the
     ecdsa-p256-sha256 value for the alg signature parameter.

RFC 9421 3.3.5:
  3.3.5.  ECDSA Using Curve P-384 DSS and SHA-384

     To sign using this algorithm, the signer applies the ECDSA signature
     algorithm defined in [FIPS186-5] using curve P-384 with the signer's
     private signing key and the signature base (Section 2.5).  The hash
     SHA-384 [RFC6234] is applied to the signature base to create the
     digest content to which the digital signature is applied (M).  The
     signature algorithm returns two integer values: r and s.  These are
     both encoded as big-endian unsigned integers, zero-padded to 48
     octets each.  These encoded values are concatenated into a single
     96-octet array consisting of the encoded value of r followed by the
     encoded value of s.  The resulting concatenation of (r, s) is a byte
     array of the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the ECDSA
     signature algorithm defined in [FIPS186-5] using the public key
     portion of the verification key material and the signature base
     recreated as described in Section 3.2.  The hash function SHA-384
     [RFC6234] is applied to the signature base to create the digest
     content to which the signature verification function is applied (M).
     The verifier extracts the HTTP message signature to be verified (S)
     as described in Section 3.2.  This value is a 96-octet array
     consisting of the encoded values of r and s concatenated in order.
     These are both encoded as big-endian unsigned integers, zero-padded
     to 48 octets each.  The resulting signature value (r, s) is used as
     input to the signature verification function.  The results of the
     verification function indicate whether the signature presented is
     valid.

     Note that the output of ECDSA signature algorithms is non-
     deterministic; therefore, it is not correct to recalculate a new
     signature on the signature base and compare the results to an
     existing signature.  Instead, the verification algorithm defined here
     needs to be used.  See Section 7.3.5.

     The use of this algorithm can be indicated at runtime using the
     ecdsa-p384-sha384 value for the alg signature parameter.
-/
/-- A big-endian unsigned integer (§§3.3.4, 3.3.5). -/
def bigEndian (octets : List UInt8) : Nat :=
  octets.foldl (fun value octet => value * 256 + octet.toNat) 0

/- RFC text (verbatim):
RFC 9421 3.3:
  3.3.  Signature Algorithms

     An HTTP message signature MUST use a cryptographic digital signature
     or MAC method that is appropriate for the key material, environment,
     and needs of the signer and verifier.  This specification does not
     strictly limit the available signature algorithms, and any signature
     algorithm that meets these basic requirements MAY be used by an
     application of HTTP message signatures.

     For each signing method, HTTP_SIGN takes as its input the signature
     base defined in Section 2.5 as a byte array (M) and the signing key
     material (Ks), and outputs the resultant signature as a byte array
     (S):

     HTTP_SIGN (M, Ks)  ->  S

     For each verification method, HTTP_VERIFY takes as its input the
     regenerated signature base defined in Section 2.5 as a byte array
     (M), the verification key material (Kv), and the presented signature
     to be verified as a byte array (S), and outputs the verification
     result (V) as a Boolean:

     HTTP_VERIFY (M, Kv, S) -> V

     The following sections contain several common signature algorithms
     and demonstrate how these cryptographic primitives map to the
     HTTP_SIGN and HTTP_VERIFY definitions above.  Which method to use can
     be communicated through the explicit algorithm (alg) signature
     parameter (Section 2.3), by reference to the key material, or through
     mutual agreement between the signer and verifier.  Signature
     algorithms selected using the alg parameter MUST use values from the
     "HTTP Signature Algorithms" registry (Section 6.2).

RFC 9421 3.3.1:
  3.3.1.  RSASSA-PSS Using SHA-512

     To sign using this algorithm, the signer applies the RSASSA-PSS-SIGN
     (K, M) function defined in [RFC8017] with the signer's private
     signing key (K) and the signature base (M) (Section 2.5).  The mask
     generation function is MGF1 as specified in [RFC8017] with a hash
     function of SHA-512 [RFC6234].  The salt length (sLen) is 64 bytes.
     The hash function (Hash) SHA-512 [RFC6234] is applied to the
     signature base to create the digest content to which the digital
     signature is applied.  The resulting signed content byte array (S) is
     the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the RSASSA-PSS-
     VERIFY ((n, e), M, S) function [RFC8017] using the public key portion
     of the verification key material (n, e) and the signature base (M)
     recreated as described in Section 3.2.  The mask generation function
     is MGF1 as specified in [RFC8017] with a hash function of SHA-512
     [RFC6234].  The salt length (sLen) is 64 bytes.  The hash function
     (Hash) SHA-512 [RFC6234] is applied to the signature base to create
     the digest content to which the verification function is applied.
     The verifier extracts the HTTP message signature to be verified (S)
     as described in Section 3.2.  The results of the verification
     function indicate whether the signature presented is valid.

     Note that the output of the RSASSA-PSS algorithm is non-
     deterministic; therefore, it is not correct to recalculate a new
     signature on the signature base and compare the results to an
     existing signature.  Instead, the verification algorithm defined here
     needs to be used.  See Section 7.3.5.

     The use of this algorithm can be indicated at runtime using the rsa-
     pss-sha512 value for the alg signature parameter.

RFC 9421 3.3.2:
  3.3.2.  RSASSA-PKCS1-v1_5 Using SHA-256

     To sign using this algorithm, the signer applies the RSASSA-
     PKCS1-V1_5-SIGN (K, M) function defined in [RFC8017] with the
     signer's private signing key (K) and the signature base (M)
     (Section 2.5).  The hash SHA-256 [RFC6234] is applied to the
     signature base to create the digest content to which the digital
     signature is applied.  The resulting signed content byte array (S) is
     the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the RSASSA-
     PKCS1-V1_5-VERIFY ((n, e), M, S) function [RFC8017] using the public
     key portion of the verification key material (n, e) and the signature
     base (M) recreated as described in Section 3.2.  The hash function
     SHA-256 [RFC6234] is applied to the signature base to create the
     digest content to which the verification function is applied.  The
     verifier extracts the HTTP message signature to be verified (S) as
     described in Section 3.2.  The results of the verification function
     indicate whether the signature presented is valid.

     The use of this algorithm can be indicated at runtime using the rsa-
     v1_5-sha256 value for the alg signature parameter.

RFC 9421 3.3.3:
  3.3.3.  HMAC Using SHA-256

     To sign and verify using this algorithm, the signer applies the HMAC
     function [RFC2104] with the shared signing key (K) and the signature
     base (text) (Section 2.5).  The hash function SHA-256 [RFC6234] is
     applied to the signature base to create the digest content to which
     the HMAC is applied, giving the signature result.

     For signing, the resulting value is the HTTP message signature output
     used in Section 3.1.

     For verification, the verifier extracts the HTTP message signature to
     be verified (S) as described in Section 3.2.  The output of the HMAC
     function is compared bytewise to the value of the HTTP message
     signature, and the results of the comparison determine the validity
     of the signature presented.

     The use of this algorithm can be indicated at runtime using the hmac-
     sha256 value for the alg signature parameter.

RFC 9421 3.3.4:
  3.3.4.  ECDSA Using Curve P-256 DSS and SHA-256

     To sign using this algorithm, the signer applies the ECDSA signature
     algorithm defined in [FIPS186-5] using curve P-256 with the signer's
     private signing key and the signature base (Section 2.5).  The hash
     SHA-256 [RFC6234] is applied to the signature base to create the
     digest content to which the digital signature is applied (M).  The
     signature algorithm returns two integer values: r and s.  These are
     both encoded as big-endian unsigned integers, zero-padded to 32
     octets each.  These encoded values are concatenated into a single
     64-octet array consisting of the encoded value of r followed by the
     encoded value of s.  The resulting concatenation of (r, s) is a byte
     array of the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the ECDSA
     signature algorithm defined in [FIPS186-5] using the public key
     portion of the verification key material and the signature base
     recreated as described in Section 3.2.  The hash function SHA-256
     [RFC6234] is applied to the signature base to create the digest
     content to which the signature verification function is applied (M).
     The verifier extracts the HTTP message signature to be verified (S)
     as described in Section 3.2.  This value is a 64-octet array
     consisting of the encoded values of r and s concatenated in order.
     These are both encoded as big-endian unsigned integers, zero-padded
     to 32 octets each.  The resulting signature value (r, s) is used as
     input to the signature verification function.  The results of the
     verification function indicate whether the signature presented is
     valid.

     Note that the output of ECDSA signature algorithms is non-
     deterministic; therefore, it is not correct to recalculate a new
     signature on the signature base and compare the results to an
     existing signature.  Instead, the verification algorithm defined here
     needs to be used.  See Section 7.3.5.

     The use of this algorithm can be indicated at runtime using the
     ecdsa-p256-sha256 value for the alg signature parameter.

RFC 9421 3.3.5:
  3.3.5.  ECDSA Using Curve P-384 DSS and SHA-384

     To sign using this algorithm, the signer applies the ECDSA signature
     algorithm defined in [FIPS186-5] using curve P-384 with the signer's
     private signing key and the signature base (Section 2.5).  The hash
     SHA-384 [RFC6234] is applied to the signature base to create the
     digest content to which the digital signature is applied (M).  The
     signature algorithm returns two integer values: r and s.  These are
     both encoded as big-endian unsigned integers, zero-padded to 48
     octets each.  These encoded values are concatenated into a single
     96-octet array consisting of the encoded value of r followed by the
     encoded value of s.  The resulting concatenation of (r, s) is a byte
     array of the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the verifier applies the ECDSA
     signature algorithm defined in [FIPS186-5] using the public key
     portion of the verification key material and the signature base
     recreated as described in Section 3.2.  The hash function SHA-384
     [RFC6234] is applied to the signature base to create the digest
     content to which the signature verification function is applied (M).
     The verifier extracts the HTTP message signature to be verified (S)
     as described in Section 3.2.  This value is a 96-octet array
     consisting of the encoded values of r and s concatenated in order.
     These are both encoded as big-endian unsigned integers, zero-padded
     to 48 octets each.  The resulting signature value (r, s) is used as
     input to the signature verification function.  The results of the
     verification function indicate whether the signature presented is
     valid.

     Note that the output of ECDSA signature algorithms is non-
     deterministic; therefore, it is not correct to recalculate a new
     signature on the signature base and compare the results to an
     existing signature.  Instead, the verification algorithm defined here
     needs to be used.  See Section 7.3.5.

     The use of this algorithm can be indicated at runtime using the
     ecdsa-p384-sha384 value for the alg signature parameter.

RFC 9421 3.3.6:
  3.3.6.  EdDSA Using Curve edwards25519

     To sign using this algorithm, the signer applies the Ed25519
     algorithm defined in Section 5.1.6 of [RFC8032] with the signer's
     private signing key and the signature base (Section 2.5).  The
     signature base is taken as the input message (M) with no prehash
     function.  The signature is a 64-octet concatenation of R and S as
     specified in Section 5.1.6 of [RFC8032], and this is taken as a byte
     array for the HTTP message signature output used in Section 3.1.

     To verify using this algorithm, the signer applies the Ed25519
     algorithm defined in Section 5.1.7 of [RFC8032] using the public key
     portion of the verification key material (A) and the signature base
     recreated as described in Section 3.2.  The signature base is taken
     as the input message (M) with no prehash function.  The signature to
     be verified is processed as the 64-octet concatenation of R and S as
     specified in Section 5.1.7 of [RFC8032].  The results of the
     verification function indicate whether the signature presented is
     valid.

     The use of this algorithm can be indicated at runtime using the
     ed25519 value for the alg signature parameter.
-/
/-- `HTTP_VERIFY (M, Kv, S) -> V` for each registered algorithm, RFC 9421
    §§3.3.1–3.3.6. HMAC compares the recomputed value bytewise. An ECDSA
    signature is r then s, each zero-padded to the curve's octet length, so a
    signature of any other length does not verify. -/
def registeredVerify (primitives : Primitives Key) :
    RegisteredAlgorithm → List UInt8 → Key → List UInt8 → Bool
  | .rsaPssSha512, base, key, signature => primitives.rsassaPssSha512 key base signature
  | .rsaV15Sha256, base, key, signature => primitives.rsassaPkcs1Sha256 key base signature
  | .hmacSha256, base, key, signature => primitives.hmacSha256 key base == signature
  | .ecdsaP256Sha256, base, key, signature =>
    signature.length == 64 &&
      primitives.ecdsaP256Sha256 key base (bigEndian (signature.take 32))
        (bigEndian (signature.drop 32))
  | .ecdsaP384Sha384, base, key, signature =>
    signature.length == 96 &&
      primitives.ecdsaP384Sha384 key base (bigEndian (signature.take 48))
        (bigEndian (signature.drop 48))
  | .ed25519, base, key, signature =>
    signature.length == 64 && primitives.ed25519 key base signature

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
         configuration or external protocol negotiation, the verifier will
         use the applicable technique to obtain the key material from this
         external knowledge.  If the key is identified in the signature
         parameters, the verifier will dereference the key identifier to
         appropriate key material to use with the signature.  The verifier
         has to determine the trustworthiness of the key material for the
         context in which the signature is presented.  If a key is
         identified that the verifier does not know or trust for this
         request or that does not match something preconfigured, the
         verification MUST fail.

     6.  Determine the algorithm to apply for verification:

         6.1.  Start with the set of allowable algorithms known to the
               application.  If any of the following steps select an
               algorithm that is not in this set, the signature validation
               fails.

         6.2.  If the algorithm is known through external means such as
               static configuration or external protocol negotiation, the
               verifier will use that algorithm.

         6.3.  If the algorithm can be determined from the keying
               material, such as through an algorithm field on the key
               value itself, the verifier will use that algorithm.

         6.4.  If the algorithm is explicitly stated in the signature
               parameters using a value from the "HTTP Signature
               Algorithms" registry, the verifier will use the referenced
               algorithm.

         6.5.  If the algorithm is specified in more than one location
               (e.g., a combination of static configuration, the algorithm
               signature parameter, and the key material itself), the
               resolved algorithms MUST be the same.  If the algorithms
               are not the same, the verifier MUST fail the verification.

     7.  Use the received HTTP message and the parsed signature parameters
         to recreate the signature base, using the algorithm defined in
         Section 2.5.  The value of the @signature-params input is the
         value of the Signature-Input field for this signature serialized
         according to the rules described in Section 2.3.  Note that this
         does not include the signature's label from the Signature-Input
         field.

     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.  The HTTP_VERIFY primitive and several concrete
         algorithms are defined in Section 3.3.

     9.  The results of the verification algorithm function are the final
         results of the cryptographic verification function.

     If any of the above steps fail or produce an error, the signature
     validation fails.

     For example, verifying the signature with the label sig1 of the
     following message with the test-key-rsa-pss key (see Appendix B.1.2)
     and the RSASSA-PSS algorithm described in Section 3.3.1:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18
     Signature-Input: sig1=("@method" "@authority" "@path" \
       "content-digest" "content-length" "content-type")\
       ;created=1618884473;keyid="test-key-rsa-pss"
     Signature: sig1=:HIbjHC5rS0BYaa9v4QfD4193TORw7u9edguPh0AW3dMq9WImrl\
       FrCGUDih47vAxi4L2YRZ3XMJc1uOKk/J0ZmZ+wcta4nKIgBkKq0rM9hs3CQyxXGxH\
       LMCy8uqK488o+9jrptQ+xFPHK7a9sRL1IXNaagCNN3ZxJsYapFj+JXbmaI5rtAdSf\
       SvzPuBCh+ARHBmWuNo1UzVVdHXrl8ePL4cccqlazIJdC4QEjrF+Sn4IxBQzTZsL9y\
       9TP5FsZYzHvDqbInkTNigBcE9cKOYNFCn4D/WM7F6TNuZO9EgtzepLWcjTymlHzK7\
       aXq6Am6sfOrpIC49yXjj3ae6HRalVc/g==:

     {"hello": "world"}

     With the additional requirements that at least the method, authority,
     path, content-digest, content-length, and content-type entries be
     signed, and that the signature creation timestamp be recent enough at
     the time of verification, the verification passes.

RFC 9421 3.2.1:
  3.2.1.  Enforcing Application Requirements

     The verification requirements specified in this document are intended
     as a baseline set of restrictions that are generally applicable to
     all use cases.  Applications using HTTP message signatures MAY impose
     requirements above and beyond those specified by this document, as
     appropriate for their use case.

     Some non-normative examples of additional requirements an application
     might define are:

     *  Requiring a specific set of header fields to be signed (e.g.,
        Authorization, Content-Digest).

     *  Enforcing a maximum signature age from the time of the created
        timestamp.

     *  Rejecting signatures past the expiration time in the expires
        timestamp.  Note that the expiration time is a hint from the
        signer and that a verifier can always reject a signature ahead of
        its expiration time.

     *  Prohibiting certain signature metadata parameters, such as runtime
        algorithm signaling with the alg parameter when the algorithm is
        determined from the key information.

     *  Ensuring successful dereferencing of the keyid parameter to valid
        and appropriate key material.

     *  Prohibiting the use of certain algorithms or mandating the use of
        a specific algorithm.

     *  Requiring keys to be of a certain size (e.g., 2048 bits vs. 1024
        bits).

     *  Enforcing uniqueness of the nonce parameter.

     *  Requiring an application-specific value for the tag parameter.

     Application-specific requirements are expected and encouraged.  When
     an application defines additional requirements, it MUST enforce them
     during the signature verification process, and signature verification
     MUST fail if the signature does not conform to the application's
     requirements.

     Applications MUST enforce the requirements defined in this document.
     Regardless of use case, applications MUST NOT accept signatures that
     do not conform to these requirements.
-/
/-- What RFC 9421 §3.2 takes from the verifier and its application. -/
structure Verifier (Key Algorithm : Type) where
  /-- Step 1.1: "determine which signature should be processed for this
      message based on the policy and configuration of the verifier". `none`
      when no applicable signature is found. -/
  select : List (String × Input × List UInt8) → Option String
  /-- Step 4 and §3.2.1: the application's additional requirements on the
      covered components and the signature parameters. -/
  requirements : Input → Bool
  /-- Step 5: the key material for this signature, known and trusted for this
      request. `none` when the verifier "does not know or trust" the key
      identified or it "does not match something preconfigured". -/
  key : Input → Option Key
  /-- Step 6.1: "the set of allowable algorithms known to the application". -/
  allowed : Algorithm → Bool
  /-- Step 6.2: the algorithm "known through external means such as static
      configuration or external protocol negotiation". -/
  configured : Option Algorithm
  /-- Step 6.3: the algorithm "determined from the keying material". -/
  ofKey : Key → Option Algorithm
  /-- Step 6.4 and §3.3: the "HTTP Signature Algorithms" registry, from an
      `alg` parameter value to its algorithm. -/
  registry : String → Option Algorithm
  /-- Step 8: "If the key material is appropriate for the algorithm". -/
  appropriate : Key → Algorithm → Bool
  /-- §3.3: `HTTP_VERIFY (M, Kv, S) -> V`. -/
  httpVerify : Algorithm → List UInt8 → Key → List UInt8 → Bool

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
         configuration or external protocol negotiation, the verifier will
         use the applicable technique to obtain the key material from this
         external knowledge.  If the key is identified in the signature
         parameters, the verifier will dereference the key identifier to
         appropriate key material to use with the signature.  The verifier
         has to determine the trustworthiness of the key material for the
         context in which the signature is presented.  If a key is
         identified that the verifier does not know or trust for this
         request or that does not match something preconfigured, the
         verification MUST fail.

     6.  Determine the algorithm to apply for verification:

         6.1.  Start with the set of allowable algorithms known to the
               application.  If any of the following steps select an
               algorithm that is not in this set, the signature validation
               fails.

         6.2.  If the algorithm is known through external means such as
               static configuration or external protocol negotiation, the
               verifier will use that algorithm.

         6.3.  If the algorithm can be determined from the keying
               material, such as through an algorithm field on the key
               value itself, the verifier will use that algorithm.

         6.4.  If the algorithm is explicitly stated in the signature
               parameters using a value from the "HTTP Signature
               Algorithms" registry, the verifier will use the referenced
               algorithm.

         6.5.  If the algorithm is specified in more than one location
               (e.g., a combination of static configuration, the algorithm
               signature parameter, and the key material itself), the
               resolved algorithms MUST be the same.  If the algorithms
               are not the same, the verifier MUST fail the verification.

     7.  Use the received HTTP message and the parsed signature parameters
         to recreate the signature base, using the algorithm defined in
         Section 2.5.  The value of the @signature-params input is the
         value of the Signature-Input field for this signature serialized
         according to the rules described in Section 2.3.  Note that this
         does not include the signature's label from the Signature-Input
         field.

     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.  The HTTP_VERIFY primitive and several concrete
         algorithms are defined in Section 3.3.

     9.  The results of the verification algorithm function are the final
         results of the cryptographic verification function.

     If any of the above steps fail or produce an error, the signature
     validation fails.

     For example, verifying the signature with the label sig1 of the
     following message with the test-key-rsa-pss key (see Appendix B.1.2)
     and the RSASSA-PSS algorithm described in Section 3.3.1:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18
     Signature-Input: sig1=("@method" "@authority" "@path" \
       "content-digest" "content-length" "content-type")\
       ;created=1618884473;keyid="test-key-rsa-pss"
     Signature: sig1=:HIbjHC5rS0BYaa9v4QfD4193TORw7u9edguPh0AW3dMq9WImrl\
       FrCGUDih47vAxi4L2YRZ3XMJc1uOKk/J0ZmZ+wcta4nKIgBkKq0rM9hs3CQyxXGxH\
       LMCy8uqK488o+9jrptQ+xFPHK7a9sRL1IXNaagCNN3ZxJsYapFj+JXbmaI5rtAdSf\
       SvzPuBCh+ARHBmWuNo1UzVVdHXrl8ePL4cccqlazIJdC4QEjrF+Sn4IxBQzTZsL9y\
       9TP5FsZYzHvDqbInkTNigBcE9cKOYNFCn4D/WM7F6TNuZO9EgtzepLWcjTymlHzK7\
       aXq6Am6sfOrpIC49yXjj3ae6HRalVc/g==:

     {"hello": "world"}

     With the additional requirements that at least the method, authority,
     path, content-digest, content-length, and content-type entries be
     signed, and that the signature creation timestamp be recent enough at
     the time of verification, the verification passes.
-/
inductive VerifyError where
  /-- Steps 1 to 3: the fields do not parse, or a signature has no input
      with the same label. -/
  | fields (error : Error)
  /-- Step 1.1: no applicable signature. -/
  | notApplicable
  /-- Step 4 and §3.2.1. -/
  | requirements
  /-- Step 5. -/
  | key
  /-- Step 6. -/
  | algorithm
  /-- Step 7: the signature base cannot be recreated. -/
  | base (error : Error)
  /-- Steps 8 and 9. -/
  | signature
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9421 2.3:
  2.3.  Signature Parameters

     HTTP message signatures have metadata properties that provide
     information regarding the signature's generation and verification,
     consisting of the ordered set of covered components and the ordered
     set of parameters, where the parameters include a timestamp of
     signature creation, identifiers for verification key material, and
     other utilities.  This metadata is represented by a special message
     component in the signature base for signature parameters; this
     special message component is treated slightly differently from other
     message components.  Specifically, the signature parameters message
     component is REQUIRED as the last line of the signature base
     (Section 2.5), and the component identifier MUST NOT be enumerated
     within the set of covered components for any signature, including
     itself.

     The signature parameters component name is @signature-params.

     The signature parameters component value is the serialization of the
     signature parameters for this signature, including the covered
     components ordered set with all associated parameters.  These
     parameters include any of the following:

     created:  Creation time as a UNIX timestamp value of type Integer.
        Sub-second precision is not supported.  The inclusion of this
        parameter is RECOMMENDED.

     expires:  Expiration time as a UNIX timestamp value of type Integer.
        Sub-second precision is not supported.

     nonce:  A random unique value generated for this signature as a
        String value.

     alg:  The HTTP message signature algorithm from the "HTTP Signature
        Algorithms" registry, as a String value.

     keyid:  The identifier for the key material as a String value.

     tag:  An application-specific tag for the signature as a String
        value.  This value is used by applications to help identify
        signatures relevant for specific applications or protocols.

     Additional parameters can be defined in the "HTTP Signature Metadata
     Parameters" registry (Section 6.3).  Note that the parameters are not
     in any general order, but once an ordering is chosen for a given set
     of parameters, it cannot be changed without altering the signature
     parameters value.

     The signature parameters component value is serialized as a
     parameterized Inner List using the rules provided in Section 4 of
     [STRUCTURED-FIELDS] as follows:

     1.  Let the output be an empty string.

     2.  Determine an order for the component identifiers of the covered
         components, not including the @signature-params component
         identifier itself.  Once this order is chosen, it cannot be
         changed.  This order MUST be the same order as that used in
         creating the signature base (Section 2.5).

     3.  Serialize the component identifiers of the covered components,
         including all parameters, as an ordered Inner List of String
         values according to Section 4.1.1.1 of [STRUCTURED-FIELDS]; then,
         append this to the output.  Note that the component identifiers
         can include their own parameters, and these parameters are
         ordered sets.  Once an order is chosen for a component's
         parameters, the order cannot be changed.

     4.  Determine an order for any signature parameters.  Once this order
         is chosen, it cannot be changed.

     5.  Append the parameters to the Inner List in order according to
         Section 4.1.1.2 of [STRUCTURED-FIELDS], skipping parameters that
         are not available or not used for this message signature.

     6.  The output contains the signature parameters component value.

     Note that the Inner List serialization from Section 4.1.1.1 of
     [STRUCTURED-FIELDS] is used for the covered component value instead
     of the List serialization from Section 4.1.1 of [STRUCTURED-FIELDS]
     in order to facilitate parallelism with this value's inclusion in the
     Signature-Input field, as discussed in Section 4.1.

     This example shows the serialized component value for the parameters
     of an example message signature:

     NOTE: '\' line wrapping per RFC 8792

     ("@target-uri" "@authority" "date" "cache-control")\
       ;keyid="test-key-rsa-pss";alg="rsa-pss-sha512";\
       created=1618884475;expires=1618884775

     Note that an HTTP message could contain multiple signatures
     (Section 4.3), but only the signature parameters used for a single
     signature are included in a given signature parameters entry.
-/
/-- The explicit `alg` signature parameter (§2.3), a String. -/
def explicitAlgorithm (input : Input) : Option String :=
  match input.metadata.find? (fun parameter => parameter.1 == "alg") with
  | some (_, .string value) => some (String.ofList value)
  | _ => none

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
         configuration or external protocol negotiation, the verifier will
         use the applicable technique to obtain the key material from this
         external knowledge.  If the key is identified in the signature
         parameters, the verifier will dereference the key identifier to
         appropriate key material to use with the signature.  The verifier
         has to determine the trustworthiness of the key material for the
         context in which the signature is presented.  If a key is
         identified that the verifier does not know or trust for this
         request or that does not match something preconfigured, the
         verification MUST fail.

     6.  Determine the algorithm to apply for verification:

         6.1.  Start with the set of allowable algorithms known to the
               application.  If any of the following steps select an
               algorithm that is not in this set, the signature validation
               fails.

         6.2.  If the algorithm is known through external means such as
               static configuration or external protocol negotiation, the
               verifier will use that algorithm.

         6.3.  If the algorithm can be determined from the keying
               material, such as through an algorithm field on the key
               value itself, the verifier will use that algorithm.

         6.4.  If the algorithm is explicitly stated in the signature
               parameters using a value from the "HTTP Signature
               Algorithms" registry, the verifier will use the referenced
               algorithm.

         6.5.  If the algorithm is specified in more than one location
               (e.g., a combination of static configuration, the algorithm
               signature parameter, and the key material itself), the
               resolved algorithms MUST be the same.  If the algorithms
               are not the same, the verifier MUST fail the verification.

     7.  Use the received HTTP message and the parsed signature parameters
         to recreate the signature base, using the algorithm defined in
         Section 2.5.  The value of the @signature-params input is the
         value of the Signature-Input field for this signature serialized
         according to the rules described in Section 2.3.  Note that this
         does not include the signature's label from the Signature-Input
         field.

     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.  The HTTP_VERIFY primitive and several concrete
         algorithms are defined in Section 3.3.

     9.  The results of the verification algorithm function are the final
         results of the cryptographic verification function.

     If any of the above steps fail or produce an error, the signature
     validation fails.

     For example, verifying the signature with the label sig1 of the
     following message with the test-key-rsa-pss key (see Appendix B.1.2)
     and the RSASSA-PSS algorithm described in Section 3.3.1:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18
     Signature-Input: sig1=("@method" "@authority" "@path" \
       "content-digest" "content-length" "content-type")\
       ;created=1618884473;keyid="test-key-rsa-pss"
     Signature: sig1=:HIbjHC5rS0BYaa9v4QfD4193TORw7u9edguPh0AW3dMq9WImrl\
       FrCGUDih47vAxi4L2YRZ3XMJc1uOKk/J0ZmZ+wcta4nKIgBkKq0rM9hs3CQyxXGxH\
       LMCy8uqK488o+9jrptQ+xFPHK7a9sRL1IXNaagCNN3ZxJsYapFj+JXbmaI5rtAdSf\
       SvzPuBCh+ARHBmWuNo1UzVVdHXrl8ePL4cccqlazIJdC4QEjrF+Sn4IxBQzTZsL9y\
       9TP5FsZYzHvDqbInkTNigBcE9cKOYNFCn4D/WM7F6TNuZO9EgtzepLWcjTymlHzK7\
       aXq6Am6sfOrpIC49yXjj3ae6HRalVc/g==:

     {"hello": "world"}

     With the additional requirements that at least the method, authority,
     path, content-digest, content-length, and content-type entries be
     signed, and that the signature creation timestamp be recent enough at
     the time of verification, the verification passes.
-/
/-- Step 6.5: algorithms from more than one place "MUST be the same". -/
def agree [DecidableEq Algorithm] : List Algorithm → Option Algorithm
  | [] => none
  | first :: rest => if rest.all (· == first) then some first else none

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
         configuration or external protocol negotiation, the verifier will
         use the applicable technique to obtain the key material from this
         external knowledge.  If the key is identified in the signature
         parameters, the verifier will dereference the key identifier to
         appropriate key material to use with the signature.  The verifier
         has to determine the trustworthiness of the key material for the
         context in which the signature is presented.  If a key is
         identified that the verifier does not know or trust for this
         request or that does not match something preconfigured, the
         verification MUST fail.

     6.  Determine the algorithm to apply for verification:

         6.1.  Start with the set of allowable algorithms known to the
               application.  If any of the following steps select an
               algorithm that is not in this set, the signature validation
               fails.

         6.2.  If the algorithm is known through external means such as
               static configuration or external protocol negotiation, the
               verifier will use that algorithm.

         6.3.  If the algorithm can be determined from the keying
               material, such as through an algorithm field on the key
               value itself, the verifier will use that algorithm.

         6.4.  If the algorithm is explicitly stated in the signature
               parameters using a value from the "HTTP Signature
               Algorithms" registry, the verifier will use the referenced
               algorithm.

         6.5.  If the algorithm is specified in more than one location
               (e.g., a combination of static configuration, the algorithm
               signature parameter, and the key material itself), the
               resolved algorithms MUST be the same.  If the algorithms
               are not the same, the verifier MUST fail the verification.

     7.  Use the received HTTP message and the parsed signature parameters
         to recreate the signature base, using the algorithm defined in
         Section 2.5.  The value of the @signature-params input is the
         value of the Signature-Input field for this signature serialized
         according to the rules described in Section 2.3.  Note that this
         does not include the signature's label from the Signature-Input
         field.

     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.  The HTTP_VERIFY primitive and several concrete
         algorithms are defined in Section 3.3.

     9.  The results of the verification algorithm function are the final
         results of the cryptographic verification function.

     If any of the above steps fail or produce an error, the signature
     validation fails.

     For example, verifying the signature with the label sig1 of the
     following message with the test-key-rsa-pss key (see Appendix B.1.2)
     and the RSASSA-PSS algorithm described in Section 3.3.1:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18
     Signature-Input: sig1=("@method" "@authority" "@path" \
       "content-digest" "content-length" "content-type")\
       ;created=1618884473;keyid="test-key-rsa-pss"
     Signature: sig1=:HIbjHC5rS0BYaa9v4QfD4193TORw7u9edguPh0AW3dMq9WImrl\
       FrCGUDih47vAxi4L2YRZ3XMJc1uOKk/J0ZmZ+wcta4nKIgBkKq0rM9hs3CQyxXGxH\
       LMCy8uqK488o+9jrptQ+xFPHK7a9sRL1IXNaagCNN3ZxJsYapFj+JXbmaI5rtAdSf\
       SvzPuBCh+ARHBmWuNo1UzVVdHXrl8ePL4cccqlazIJdC4QEjrF+Sn4IxBQzTZsL9y\
       9TP5FsZYzHvDqbInkTNigBcE9cKOYNFCn4D/WM7F6TNuZO9EgtzepLWcjTymlHzK7\
       aXq6Am6sfOrpIC49yXjj3ae6HRalVc/g==:

     {"hello": "world"}

     With the additional requirements that at least the method, authority,
     path, content-digest, content-length, and content-type entries be
     signed, and that the signature creation timestamp be recent enough at
     the time of verification, the verification passes.

RFC 9421 3.3:
  3.3.  Signature Algorithms

     An HTTP message signature MUST use a cryptographic digital signature
     or MAC method that is appropriate for the key material, environment,
     and needs of the signer and verifier.  This specification does not
     strictly limit the available signature algorithms, and any signature
     algorithm that meets these basic requirements MAY be used by an
     application of HTTP message signatures.

     For each signing method, HTTP_SIGN takes as its input the signature
     base defined in Section 2.5 as a byte array (M) and the signing key
     material (Ks), and outputs the resultant signature as a byte array
     (S):

     HTTP_SIGN (M, Ks)  ->  S

     For each verification method, HTTP_VERIFY takes as its input the
     regenerated signature base defined in Section 2.5 as a byte array
     (M), the verification key material (Kv), and the presented signature
     to be verified as a byte array (S), and outputs the verification
     result (V) as a Boolean:

     HTTP_VERIFY (M, Kv, S) -> V

     The following sections contain several common signature algorithms
     and demonstrate how these cryptographic primitives map to the
     HTTP_SIGN and HTTP_VERIFY definitions above.  Which method to use can
     be communicated through the explicit algorithm (alg) signature
     parameter (Section 2.3), by reference to the key material, or through
     mutual agreement between the signer and verifier.  Signature
     algorithms selected using the alg parameter MUST use values from the
     "HTTP Signature Algorithms" registry (Section 6.2).
-/
/-- RFC 9421 §3.2 step 6. An `alg` value outside the registry selects no
    algorithm (§3.3: "Signature algorithms selected using the alg parameter
    MUST use values from the 'HTTP Signature Algorithms' registry"). Every
    algorithm a step selects must be allowable (6.1), all of them must be the
    same (6.5), and at least one place must give the algorithm. -/
def resolveAlgorithm [DecidableEq Algorithm] (verifier : Verifier Key Algorithm) (key : Key)
    (input : Input) : Option Algorithm :=
  let named := (explicitAlgorithm input).bind verifier.registry
  if (explicitAlgorithm input).isSome && named.isNone then none else
  let candidates := verifier.configured.toList ++ (verifier.ofKey key).toList ++ named.toList
  if candidates.all verifier.allowed then agree candidates else none

/- RFC text (verbatim):
RFC 9421 3.3:
  3.3.  Signature Algorithms

     An HTTP message signature MUST use a cryptographic digital signature
     or MAC method that is appropriate for the key material, environment,
     and needs of the signer and verifier.  This specification does not
     strictly limit the available signature algorithms, and any signature
     algorithm that meets these basic requirements MAY be used by an
     application of HTTP message signatures.

     For each signing method, HTTP_SIGN takes as its input the signature
     base defined in Section 2.5 as a byte array (M) and the signing key
     material (Ks), and outputs the resultant signature as a byte array
     (S):

     HTTP_SIGN (M, Ks)  ->  S

     For each verification method, HTTP_VERIFY takes as its input the
     regenerated signature base defined in Section 2.5 as a byte array
     (M), the verification key material (Kv), and the presented signature
     to be verified as a byte array (S), and outputs the verification
     result (V) as a Boolean:

     HTTP_VERIFY (M, Kv, S) -> V

     The following sections contain several common signature algorithms
     and demonstrate how these cryptographic primitives map to the
     HTTP_SIGN and HTTP_VERIFY definitions above.  Which method to use can
     be communicated through the explicit algorithm (alg) signature
     parameter (Section 2.3), by reference to the key material, or through
     mutual agreement between the signer and verifier.  Signature
     algorithms selected using the alg parameter MUST use values from the
     "HTTP Signature Algorithms" registry (Section 6.2).

RFC 9421 2.5:
     4.  Produce an error if the output string contains any non-ASCII
         characters [ASCII].
-/
/-- The signature base as the byte array M of §3.3. The base is ASCII (§2.5
    step 4). -/
def baseOctets (base : String) : List UInt8 :=
  base.toList.map fun c => UInt8.ofNat c.toNat

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
         configuration or external protocol negotiation, the verifier will
         use the applicable technique to obtain the key material from this
         external knowledge.  If the key is identified in the signature
         parameters, the verifier will dereference the key identifier to
         appropriate key material to use with the signature.  The verifier
         has to determine the trustworthiness of the key material for the
         context in which the signature is presented.  If a key is
         identified that the verifier does not know or trust for this
         request or that does not match something preconfigured, the
         verification MUST fail.

     6.  Determine the algorithm to apply for verification:

         6.1.  Start with the set of allowable algorithms known to the
               application.  If any of the following steps select an
               algorithm that is not in this set, the signature validation
               fails.

         6.2.  If the algorithm is known through external means such as
               static configuration or external protocol negotiation, the
               verifier will use that algorithm.

         6.3.  If the algorithm can be determined from the keying
               material, such as through an algorithm field on the key
               value itself, the verifier will use that algorithm.

         6.4.  If the algorithm is explicitly stated in the signature
               parameters using a value from the "HTTP Signature
               Algorithms" registry, the verifier will use the referenced
               algorithm.

         6.5.  If the algorithm is specified in more than one location
               (e.g., a combination of static configuration, the algorithm
               signature parameter, and the key material itself), the
               resolved algorithms MUST be the same.  If the algorithms
               are not the same, the verifier MUST fail the verification.

     7.  Use the received HTTP message and the parsed signature parameters
         to recreate the signature base, using the algorithm defined in
         Section 2.5.  The value of the @signature-params input is the
         value of the Signature-Input field for this signature serialized
         according to the rules described in Section 2.3.  Note that this
         does not include the signature's label from the Signature-Input
         field.

     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.  The HTTP_VERIFY primitive and several concrete
         algorithms are defined in Section 3.3.

     9.  The results of the verification algorithm function are the final
         results of the cryptographic verification function.

     If any of the above steps fail or produce an error, the signature
     validation fails.

     For example, verifying the signature with the label sig1 of the
     following message with the test-key-rsa-pss key (see Appendix B.1.2)
     and the RSASSA-PSS algorithm described in Section 3.3.1:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18
     Signature-Input: sig1=("@method" "@authority" "@path" \
       "content-digest" "content-length" "content-type")\
       ;created=1618884473;keyid="test-key-rsa-pss"
     Signature: sig1=:HIbjHC5rS0BYaa9v4QfD4193TORw7u9edguPh0AW3dMq9WImrl\
       FrCGUDih47vAxi4L2YRZ3XMJc1uOKk/J0ZmZ+wcta4nKIgBkKq0rM9hs3CQyxXGxH\
       LMCy8uqK488o+9jrptQ+xFPHK7a9sRL1IXNaagCNN3ZxJsYapFj+JXbmaI5rtAdSf\
       SvzPuBCh+ARHBmWuNo1UzVVdHXrl8ePL4cccqlazIJdC4QEjrF+Sn4IxBQzTZsL9y\
       9TP5FsZYzHvDqbInkTNigBcE9cKOYNFCn4D/WM7F6TNuZO9EgtzepLWcjTymlHzK7\
       aXq6Am6sfOrpIC49yXjj3ae6HRalVc/g==:

     {"hello": "world"}

     With the additional requirements that at least the method, authority,
     path, content-digest, content-length, and content-type entries be
     signed, and that the signature creation timestamp be recent enough at
     the time of verification, the verification passes.

RFC 9421 3.2.1:
  3.2.1.  Enforcing Application Requirements

     The verification requirements specified in this document are intended
     as a baseline set of restrictions that are generally applicable to
     all use cases.  Applications using HTTP message signatures MAY impose
     requirements above and beyond those specified by this document, as
     appropriate for their use case.

     Some non-normative examples of additional requirements an application
     might define are:

     *  Requiring a specific set of header fields to be signed (e.g.,
        Authorization, Content-Digest).

     *  Enforcing a maximum signature age from the time of the created
        timestamp.

     *  Rejecting signatures past the expiration time in the expires
        timestamp.  Note that the expiration time is a hint from the
        signer and that a verifier can always reject a signature ahead of
        its expiration time.

     *  Prohibiting certain signature metadata parameters, such as runtime
        algorithm signaling with the alg parameter when the algorithm is
        determined from the key information.

     *  Ensuring successful dereferencing of the keyid parameter to valid
        and appropriate key material.

     *  Prohibiting the use of certain algorithms or mandating the use of
        a specific algorithm.

     *  Requiring keys to be of a certain size (e.g., 2048 bits vs. 1024
        bits).

     *  Enforcing uniqueness of the nonce parameter.

     *  Requiring an application-specific value for the tag parameter.

     Application-specific requirements are expected and encouraged.  When
     an application defines additional requirements, it MUST enforce them
     during the signature verification process, and signature verification
     MUST fail if the signature does not conform to the application's
     requirements.

     Applications MUST enforce the requirements defined in this document.
     Regardless of use case, applications MUST NOT accept signatures that
     do not conform to these requirements.
-/
/-- RFC 9421 §3.2, "a verifier MUST apply the following algorithm", over the
    Signature-Input and Signature field lines of the header and trailer
    sections. "If any of the above steps fail or produce an error, the
    signature validation fails." -/
def verify [DecidableEq Algorithm] (fields : StructuredFields) (verifier : Verifier Key Algorithm)
    (context : Context)
    (headerInputs headerSignatures trailerInputs trailerSignatures : List (List UInt8)) :
    Except VerifyError Unit :=
  match parseSignatureSections headerInputs headerSignatures trailerInputs trailerSignatures with
  | .error error => .error (.fields error)
  | .ok signatures =>
    match (verifier.select signatures).bind
        fun label => signatures.find? fun entry => entry.1 == label with
    | none => .error .notApplicable
    | some (_, input, signature) =>
      if !verifier.requirements input then .error .requirements else
      match verifier.key input with
      | none => .error .key
      | some key =>
        match resolveAlgorithm verifier key input with
        | none => .error .algorithm
        | some algorithm =>
          match signatureBase fields context input with
          | .error error => .error (.base error)
          | .ok base =>
            if verifier.appropriate key algorithm &&
                verifier.httpVerify algorithm (baseOctets base) key signature
            then .ok () else .error .signature

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

RFC 9421 4.1:
  4.1.  The Signature-Input HTTP Field

     The Signature-Input field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more message signatures generated from components within the
     HTTP message.  Each member describes a single message signature.  The
     member's key is the label that uniquely identifies the message
     signature within the HTTP message.  The member's value is the covered
     components ordered set serialized as an Inner List, including all
     signature metadata parameters identified by the label:

     NOTE: '\' line wrapping per RFC 8792

     Signature-Input: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       created=1618884475;keyid="test-key-rsa-pss"

     To facilitate signature validation, the Signature-Input field value
     MUST contain the same serialized value used in generating the
     signature base's @signature-params value defined in Section 2.3.
     Note that in a Structured Field value, list order and parameter order
     have to be preserved.

     The signer MAY include the Signature-Input field as a trailer to
     facilitate signing a message after its content has been processed by
     the signer.  However, since intermediaries are allowed to drop
     trailers as per [HTTP], it is RECOMMENDED that the Signature-Input
     field be included only as a header field to avoid signatures being
     inadvertently stripped from a message.

     Multiple Signature-Input fields MAY be included in a single HTTP
     message.  The signature labels MUST be unique across all field
     values.
-/
/-- The lines of one field in one section of a message, as received. -/
def rawLines (lines : FieldLines) (name : String) : List (List UInt8) :=
  lines.filterMap fun (key, value) => if lowercase key == name then some value else none

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
         configuration or external protocol negotiation, the verifier will
         use the applicable technique to obtain the key material from this
         external knowledge.  If the key is identified in the signature
         parameters, the verifier will dereference the key identifier to
         appropriate key material to use with the signature.  The verifier
         has to determine the trustworthiness of the key material for the
         context in which the signature is presented.  If a key is
         identified that the verifier does not know or trust for this
         request or that does not match something preconfigured, the
         verification MUST fail.

     6.  Determine the algorithm to apply for verification:

         6.1.  Start with the set of allowable algorithms known to the
               application.  If any of the following steps select an
               algorithm that is not in this set, the signature validation
               fails.

         6.2.  If the algorithm is known through external means such as
               static configuration or external protocol negotiation, the
               verifier will use that algorithm.

         6.3.  If the algorithm can be determined from the keying
               material, such as through an algorithm field on the key
               value itself, the verifier will use that algorithm.

         6.4.  If the algorithm is explicitly stated in the signature
               parameters using a value from the "HTTP Signature
               Algorithms" registry, the verifier will use the referenced
               algorithm.

         6.5.  If the algorithm is specified in more than one location
               (e.g., a combination of static configuration, the algorithm
               signature parameter, and the key material itself), the
               resolved algorithms MUST be the same.  If the algorithms
               are not the same, the verifier MUST fail the verification.

     7.  Use the received HTTP message and the parsed signature parameters
         to recreate the signature base, using the algorithm defined in
         Section 2.5.  The value of the @signature-params input is the
         value of the Signature-Input field for this signature serialized
         according to the rules described in Section 2.3.  Note that this
         does not include the signature's label from the Signature-Input
         field.

     8.  If the key material is appropriate for the algorithm, apply the
         appropriate HTTP_VERIFY cryptographic verification algorithm to
         the signature, recalculated signature base, key material, and
         signature value.  The HTTP_VERIFY primitive and several concrete
         algorithms are defined in Section 3.3.

     9.  The results of the verification algorithm function are the final
         results of the cryptographic verification function.

     If any of the above steps fail or produce an error, the signature
     validation fails.

     For example, verifying the signature with the label sig1 of the
     following message with the test-key-rsa-pss key (see Appendix B.1.2)
     and the RSASSA-PSS algorithm described in Section 3.3.1:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
     Host: example.com
     Date: Tue, 20 Apr 2021 02:07:55 GMT
     Content-Type: application/json
     Content-Digest: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+T\
       aPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:
     Content-Length: 18
     Signature-Input: sig1=("@method" "@authority" "@path" \
       "content-digest" "content-length" "content-type")\
       ;created=1618884473;keyid="test-key-rsa-pss"
     Signature: sig1=:HIbjHC5rS0BYaa9v4QfD4193TORw7u9edguPh0AW3dMq9WImrl\
       FrCGUDih47vAxi4L2YRZ3XMJc1uOKk/J0ZmZ+wcta4nKIgBkKq0rM9hs3CQyxXGxH\
       LMCy8uqK488o+9jrptQ+xFPHK7a9sRL1IXNaagCNN3ZxJsYapFj+JXbmaI5rtAdSf\
       SvzPuBCh+ARHBmWuNo1UzVVdHXrl8ePL4cccqlazIJdC4QEjrF+Sn4IxBQzTZsL9y\
       9TP5FsZYzHvDqbInkTNigBcE9cKOYNFCn4D/WM7F6TNuZO9EgtzepLWcjTymlHzK7\
       aXq6Am6sfOrpIC49yXjj3ae6HRalVc/g==:

     {"hello": "world"}

     With the additional requirements that at least the method, authority,
     path, content-digest, content-length, and content-type entries be
     signed, and that the signature creation timestamp be recent enough at
     the time of verification, the verification passes.
-/
/-- §3.2: verification "takes as its input the signature context (including
    the target message, particularly its Signature and Signature-Input
    fields) and the requirements for the application". -/
def verifyMessage [DecidableEq Algorithm] (fields : StructuredFields)
    (verifier : Verifier Key Algorithm) (context : Context) : Except VerifyError Unit :=
  verify fields verifier context
    (rawLines context.target.headers "signature-input")
    (rawLines context.target.headers "signature")
    (rawLines context.target.trailers "signature-input")
    (rawLines context.target.trailers "signature")

theorem agree_mem [DecidableEq Algorithm] {candidates : List Algorithm} {algorithm : Algorithm}
    (agreed : agree candidates = some algorithm) : ∀ c ∈ candidates, c = algorithm := by
  cases candidates with
  | nil => simp [agree] at agreed
  | cons first rest =>
    simp only [agree] at agreed
    split at agreed
    · rename_i same
      cases agreed
      intro c member
      rcases List.mem_cons.mp member with head | tail
      · exact head
      · simpa using List.all_eq_true.mp same c tail
    · simp at agreed

theorem agree_selected [DecidableEq Algorithm] {candidates : List Algorithm}
    {algorithm : Algorithm} (agreed : agree candidates = some algorithm) :
    algorithm ∈ candidates := by
  cases candidates with
  | nil => simp [agree] at agreed
  | cons first rest =>
    simp only [agree] at agreed
    split at agreed
    · cases agreed
      simp
    · simp at agreed

/-- What step 6 guarantees about the algorithm it selects. -/
theorem resolveAlgorithm_sound [DecidableEq Algorithm] (verifier : Verifier Key Algorithm)
    (key : Key) (input : Input) (algorithm : Algorithm)
    (resolved : resolveAlgorithm verifier key input = some algorithm) :
    verifier.allowed algorithm = true ∧
    (∀ c, verifier.configured = some c → c = algorithm) ∧
    (∀ c, verifier.ofKey key = some c → c = algorithm) ∧
    (∀ name, explicitAlgorithm input = some name → verifier.registry name = some algorithm) := by
  simp only [resolveAlgorithm] at resolved
  split at resolved
  · simp at resolved
  · rename_i registered
    split at resolved
    · rename_i allowed
      have same := agree_mem resolved
      refine ⟨List.all_eq_true.mp allowed algorithm (agree_selected resolved), ?_, ?_, ?_⟩
      · intro c configured
        exact same c (by simp [configured])
      · intro c fromKey
        exact same c (by simp [fromKey])
      · intro name explicit
        rw [explicit] at registered same
        cases found : verifier.registry name with
        | none => simp [found] at registered
        | some named => rw [same named (by simp [found])]
    · simp at resolved

/-- RFC 9421 §3.2: a positive verification passed every step. The chosen
    signature has an input with the same label, the application's
    requirements hold (§3.2.1), the key is known and trusted (step 5), one
    allowable algorithm is selected and every place that names an algorithm
    names that one (step 6), and `HTTP_VERIFY` accepts the signature over the
    recreated base under a key appropriate for the algorithm (steps 7 to 9). -/
theorem verify_sound [DecidableEq Algorithm] (fields : StructuredFields)
    (verifier : Verifier Key Algorithm) (context : Context)
    (headerInputs headerSignatures trailerInputs trailerSignatures : List (List UInt8))
    (verified : verify fields verifier context headerInputs headerSignatures trailerInputs
      trailerSignatures = .ok ()) :
    ∃ signatures label input signature key algorithm base,
      parseSignatureSections headerInputs headerSignatures trailerInputs trailerSignatures =
        .ok signatures ∧
      (verifier.select signatures).bind
        (fun chosen => signatures.find? fun entry => entry.1 == chosen) =
        some (label, input, signature) ∧
      verifier.requirements input = true ∧
      verifier.key input = some key ∧
      resolveAlgorithm verifier key input = some algorithm ∧
      signatureBase fields context input = .ok base ∧
      verifier.appropriate key algorithm = true ∧
      verifier.httpVerify algorithm (baseOctets base) key signature = true := by
  unfold verify at verified
  split at verified
  · simp at verified
  · rename_i signatures parsed
    split at verified
    · simp at verified
    · rename_i label input signature chosen
      split at verified
      · simp at verified
      · rename_i required
        split at verified
        · simp at verified
        · rename_i key trusted
          split at verified
          · simp at verified
          · rename_i algorithm resolved
            split at verified
            · simp at verified
            · rename_i base recreated
              split at verified
              · rename_i accepted
                rw [Bool.and_eq_true] at accepted
                exact ⟨signatures, label, input, signature, key, algorithm, base, parsed, chosen,
                  by simpa using required, trusted, resolved, recreated, accepted.1, accepted.2⟩
              · simp at verified

/- RFC text (verbatim):
RFC 9421 3.3.7:
  3.3.7.  JSON Web Signature (JWS) Algorithms

     If the signing algorithm is a JSON Object Signing and Encryption
     (JOSE) signing algorithm from the "JSON Web Signature and Encryption
     Algorithms" registry established by [RFC7518], the JWS algorithm
     definition determines the signature and hashing algorithms to apply
     for both signing and verification.

     For both signing and verification, the HTTP message's signature base
     (Section 2.5) is used as the entire "JWS Signing Input".  The JOSE
     Header [JWS] [RFC7517] is not used, and the signature base is not
     first encoded in Base64 before applying the algorithm.  The output of
     the JWS Signature is taken as a byte array prior to the Base64url
     encoding used in JOSE.

     The JWS algorithm MUST NOT be "none" and MUST NOT be any algorithm
     with a JOSE Implementation Requirement of "Prohibited".

     JSON Web Algorithm (JWA) values from the "JSON Web Signature and
     Encryption Algorithms" registry are not included as signature
     parameters.  Typically, the JWS algorithm can be signaled using JSON
     Web Keys (JWKs) or other mechanisms common to JOSE implementations.
     In fact, JWA values are not registered in the "HTTP Signature
     Algorithms" registry (Section 6.2), and so the explicit alg signature
     parameter is not used at all when using JOSE signing algorithms.
-/
/-- RFC 9421 §3.3.7 for a verifier that takes JOSE signing algorithms. `jws`
    names the JWS algorithm an algorithm stands for, and `joseProhibited`
    reads the JOSE Implementation Requirements column of the "JSON Web
    Signature and Encryption Algorithms" registry. -/
structure JwsConformance (verifier : Verifier Key Algorithm) (jws : Algorithm → Option String)
    (joseProhibited : String → Bool) : Prop where
  /-- "The JWS algorithm MUST NOT be 'none' and MUST NOT be any algorithm
      with a JOSE Implementation Requirement of 'Prohibited'." -/
  permitted : ∀ algorithm name, jws algorithm = some name → verifier.allowed algorithm = true →
    name ≠ "none" ∧ joseProhibited name = false
  /-- "JWA values are not registered in the 'HTTP Signature Algorithms'
      registry ..., and so the explicit alg signature parameter is not used
      at all when using JOSE signing algorithms." -/
  unregistered : ∀ name algorithm, verifier.registry name = some algorithm →
    jws algorithm = none

end SignatureBase
