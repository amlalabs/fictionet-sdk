module

public import SignatureBase.Verification.Part2

@[expose] public section

namespace SignatureBase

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
