module

public import SignatureBase.Verification.Part1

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

end SignatureBase
