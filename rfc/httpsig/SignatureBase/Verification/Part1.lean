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

end SignatureBase
