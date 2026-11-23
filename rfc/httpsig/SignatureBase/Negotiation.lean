module

public import SignatureBase

@[expose] public section

/-! RFC 9421 §5, requesting signatures with the Accept-Signature field. -/

namespace SignatureBase

/- RFC text (verbatim):
RFC 9421 5.1:
  5.1.  The Accept-Signature Field

     The Accept-Signature field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more requested message signatures to be generated from message
     components of the target HTTP message.  Each member describes a
     single message signature.  The member's key is the label that
     uniquely identifies the requested message signature within the
     context of the target HTTP message.

     The member's value is the serialization of the desired covered
     components of the target message, including any allowed component
     metadata parameters, using the serialization process defined in
     Section 2.3:

     NOTE: '\' line wrapping per RFC 8792

     Accept-Signature: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       keyid="test-key-rsa-pss";created;tag="app-123"

     The list of component identifiers indicates the exact set of
     component identifiers to be included in the requested signature,
     including all applicable component parameters.

     The signature request MAY include signature metadata parameters that
     indicate desired behavior for the signer.  The following behavior is
     defined by this specification:

     created:  The signer is requested to generate and include a creation
        time.  This parameter has no associated value when sent as a
        signature request.

     expires:  The signer is requested to generate and include an
        expiration time.  This parameter has no associated value when sent
        as a signature request.

     nonce:  The signer is requested to include the value of this
        parameter as the signature nonce in the target signature.

     alg:  The signer is requested to use the indicated signature
        algorithm from the "HTTP Signature Algorithms" registry to create
        the target signature.

     keyid:  The signer is requested to use the indicated key material to
        create the target signature.

     tag:  The signer is requested to include the value of this parameter
        as the signature tag in the target signature.
-/
/-- One member of Accept-Signature (§5.1): the desired covered components
    with their parameters, and the requested signature metadata parameters. -/
structure SignatureRequest where
  components : List Component
  parameters : List (String × StructuredFields.Bare) := []
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9421 5.1:
  5.1.  The Accept-Signature Field

     The Accept-Signature field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more requested message signatures to be generated from message
     components of the target HTTP message.  Each member describes a
     single message signature.  The member's key is the label that
     uniquely identifies the requested message signature within the
     context of the target HTTP message.

     The member's value is the serialization of the desired covered
     components of the target message, including any allowed component
     metadata parameters, using the serialization process defined in
     Section 2.3:

     NOTE: '\' line wrapping per RFC 8792

     Accept-Signature: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       keyid="test-key-rsa-pss";created;tag="app-123"

     The list of component identifiers indicates the exact set of
     component identifiers to be included in the requested signature,
     including all applicable component parameters.

     The signature request MAY include signature metadata parameters that
     indicate desired behavior for the signer.  The following behavior is
     defined by this specification:

     created:  The signer is requested to generate and include a creation
        time.  This parameter has no associated value when sent as a
        signature request.

     expires:  The signer is requested to generate and include an
        expiration time.  This parameter has no associated value when sent
        as a signature request.

     nonce:  The signer is requested to include the value of this
        parameter as the signature nonce in the target signature.

     alg:  The signer is requested to use the indicated signature
        algorithm from the "HTTP Signature Algorithms" registry to create
        the target signature.

     keyid:  The signer is requested to use the indicated key material to
        create the target signature.

     tag:  The signer is requested to include the value of this parameter
        as the signature tag in the target signature.

RFC 9651 3.1.2:
     Parameters whose value is Boolean (see Section 3.3.6) true MUST omit
     that value when serialized.  For example, the "a" parameter here is
     true, while the "b" parameter is false:

     Example-Integer: 1; a; b=?0

     Note that this requirement is only on serialization; parsers are
     still required to correctly handle the true value when it appears in
     a parameter.
-/
/-- `created` and `expires` have "no associated value when sent as a signature
    request" (RFC 9421 §5.1). RFC 9651 §3.1.2 reads that as Boolean true. `nonce`,
    `alg`, `keyid` and `tag` carry the String the signer is asked to use. -/
def requestParameterValid (name : String) (value : StructuredFields.Bare) : Bool :=
  let defined := if ["created", "expires"].contains name then value == .boolean true
    else if ["nonce", "alg", "keyid", "tag"].contains name then
      match value with | .string _ => true | _ => false
    else true
  defined && (StructuredFields.serializeBare value).isSome

/- RFC text (verbatim):
RFC 9421 5:
  5.  Requesting Signatures

     While a signer is free to attach a signature to a request or response
     without prompting, it is often desirable for a potential verifier to
     signal that it expects a signature from a potential signer using the
     Accept-Signature field.

     When the Accept-Signature field is sent in an HTTP request message,
     the field indicates that the client desires the server to sign the
     response using the identified parameters, and the target message is
     the response to this request.  All responses from resources that
     support such signature negotiation SHOULD either be uncacheable or
     contain a Vary header field that lists Accept-Signature, in order to
     prevent a cache from returning a response with a signature intended
     for a different request.

     When the Accept-Signature field is used in an HTTP response message,
     the field indicates that the server desires the client to sign its
     next request to the server with the identified parameters, and the
     target message is the client's next request.  The client can choose
     to also continue signing future requests to the same server in the
     same way.

     The target message of an Accept-Signature field MUST include all
     labeled signatures indicated in the Accept-Signature field, each
     covering the same identified components of the Accept-Signature
     field.

     The sender of an Accept-Signature field MUST include only identifiers
     that are appropriate for the type of the target message.  For
     example, if the target message is a request, the covered components
     cannot include the @status component identifier.
-/
/-- The type of the target message of an Accept-Signature field (§5): the
    response to the request that carries the field, or the client's next
    request after the response that carries it. -/
inductive TargetKind where
  | request | response
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9421 5:
  5.  Requesting Signatures

     While a signer is free to attach a signature to a request or response
     without prompting, it is often desirable for a potential verifier to
     signal that it expects a signature from a potential signer using the
     Accept-Signature field.

     When the Accept-Signature field is sent in an HTTP request message,
     the field indicates that the client desires the server to sign the
     response using the identified parameters, and the target message is
     the response to this request.  All responses from resources that
     support such signature negotiation SHOULD either be uncacheable or
     contain a Vary header field that lists Accept-Signature, in order to
     prevent a cache from returning a response with a signature intended
     for a different request.

     When the Accept-Signature field is used in an HTTP response message,
     the field indicates that the server desires the client to sign its
     next request to the server with the identified parameters, and the
     target message is the client's next request.  The client can choose
     to also continue signing future requests to the same server in the
     same way.

     The target message of an Accept-Signature field MUST include all
     labeled signatures indicated in the Accept-Signature field, each
     covering the same identified components of the Accept-Signature
     field.

     The sender of an Accept-Signature field MUST include only identifiers
     that are appropriate for the type of the target message.  For
     example, if the target message is a request, the covered components
     cannot include the @status component identifier.

RFC 9421 2.4:
  2.4.  Signing Request Components in a Response Message

     When a request message results in a signed response message, the
     signer can include portions of the request message in the signature
     base by adding the req parameter to the component identifier.

     req  A Boolean flag indicating that the component value is derived
        from the request that triggered this response message and not from
        the response message directly.

     This parameter can be applied to both HTTP fields and derived
     components that target the request, with the same semantics.  The
     component value for a message component using this parameter is
     calculated in the same manner as it is normally, but data is pulled
     from the request message instead of the target response message to
     which the signature is applied.

     Note that the same component name MAY be included with and without
     the req parameter in a single signature base, indicating the same
     named component from both the request message and the response
     message.

     The req parameter MAY be combined with other parameters as
     appropriate for the component identifier, such as the key parameter
     for a Dictionary field.

     For example, when serving a response for this request:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
-/
/-- §5: "The sender of an Accept-Signature field MUST include only
    identifiers that are appropriate for the type of the target message. For
    example, if the target message is a request, the covered components
    cannot include the @status component identifier." A request target has no
    related request, so `req` does not apply to it (§2.4). A response target
    has request-derived components only through `req`. -/
def applicable (target : TargetKind) (component : Component) : Bool :=
  validateComponent component &&
    match target with
    | .request => component.name != "@status" && !component.params.contains .req
    | .response => !derivedName component.name || component.name == "@status" ||
        component.params.contains .req

/- RFC text (verbatim):
RFC 9421 5.1:
  5.1.  The Accept-Signature Field

     The Accept-Signature field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more requested message signatures to be generated from message
     components of the target HTTP message.  Each member describes a
     single message signature.  The member's key is the label that
     uniquely identifies the requested message signature within the
     context of the target HTTP message.

     The member's value is the serialization of the desired covered
     components of the target message, including any allowed component
     metadata parameters, using the serialization process defined in
     Section 2.3:

     NOTE: '\' line wrapping per RFC 8792

     Accept-Signature: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       keyid="test-key-rsa-pss";created;tag="app-123"

     The list of component identifiers indicates the exact set of
     component identifiers to be included in the requested signature,
     including all applicable component parameters.

     The signature request MAY include signature metadata parameters that
     indicate desired behavior for the signer.  The following behavior is
     defined by this specification:

     created:  The signer is requested to generate and include a creation
        time.  This parameter has no associated value when sent as a
        signature request.

     expires:  The signer is requested to generate and include an
        expiration time.  This parameter has no associated value when sent
        as a signature request.

     nonce:  The signer is requested to include the value of this
        parameter as the signature nonce in the target signature.

     alg:  The signer is requested to use the indicated signature
        algorithm from the "HTTP Signature Algorithms" registry to create
        the target signature.

     keyid:  The signer is requested to use the indicated key material to
        create the target signature.

     tag:  The signer is requested to include the value of this parameter
        as the signature tag in the target signature.
-/
def decodeRequest (member : StructuredFields.Member) : Except Error SignatureRequest := do
  let .inner items params := member | throw .malformedField
  return ⟨← items.mapM decodeComponent, params.map fun (k, v) => (String.ofList k, v)⟩

/- RFC text (verbatim):
RFC 9421 5.2:
  5.2.  Processing an Accept-Signature

     The receiver of an Accept-Signature field fulfills that header as
     follows:

     1.  Parse the field value as a Dictionary.

     2.  For each member of the Dictionary:

         2.1.  The key is taken as the label of the output signature as
               specified in Section 4.1.

         2.2.  Parse the value of the member to obtain the set of covered
               component identifiers.

         2.3.  Determine that the covered components are applicable to the
               target message.  If not, the process fails and returns an
               error.

         2.4.  Process the requested parameters, such as the signing
               algorithm and key material.  If any requested parameters
               cannot be fulfilled or if the requested parameters conflict
               with those deemed appropriate to the target message, the
               process fails and returns an error.

         2.5.  Select and generate any additional parameters necessary for
               completing the signature.

         2.6.  Create the HTTP message signature over the target message.

         2.7.  Create the Signature-Input and Signature field values, and
               associate them with the label.

     3.  Optionally create any additional Signature-Input and Signature
         field values, with unique labels not found in the Accept-
         Signature field.

     4.  Combine all labeled Signature-Input and Signature field values,
         and attach both fields to the target message.

     By this process, a signature applied to a target message MUST have
     the same label, MUST include the same set of covered components, MUST
     process all requested parameters, and MAY have additional parameters.

     The receiver of an Accept-Signature field MAY ignore any signature
     request that does not fit application parameters.

     The target message MAY include additional signatures not specified by
     the Accept-Signature field.  For example, to cover additional message
     components, the signer can create a second signature that includes
     the additional components as well as the signature output of the
     requested signature.

RFC 9421 5.1:
  5.1.  The Accept-Signature Field

     The Accept-Signature field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more requested message signatures to be generated from message
     components of the target HTTP message.  Each member describes a
     single message signature.  The member's key is the label that
     uniquely identifies the requested message signature within the
     context of the target HTTP message.

     The member's value is the serialization of the desired covered
     components of the target message, including any allowed component
     metadata parameters, using the serialization process defined in
     Section 2.3:

     NOTE: '\' line wrapping per RFC 8792

     Accept-Signature: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       keyid="test-key-rsa-pss";created;tag="app-123"

     The list of component identifiers indicates the exact set of
     component identifiers to be included in the requested signature,
     including all applicable component parameters.

     The signature request MAY include signature metadata parameters that
     indicate desired behavior for the signer.  The following behavior is
     defined by this specification:

     created:  The signer is requested to generate and include a creation
        time.  This parameter has no associated value when sent as a
        signature request.

     expires:  The signer is requested to generate and include an
        expiration time.  This parameter has no associated value when sent
        as a signature request.

     nonce:  The signer is requested to include the value of this
        parameter as the signature nonce in the target signature.

     alg:  The signer is requested to use the indicated signature
        algorithm from the "HTTP Signature Algorithms" registry to create
        the target signature.

     keyid:  The signer is requested to use the indicated key material to
        create the target signature.

     tag:  The signer is requested to include the value of this parameter
        as the signature tag in the target signature.
-/
/-- §5.2 steps 2.2 and 2.3 for one member, and the parameter forms of §5.1. -/
def validateRequest (target : TargetKind) (request : SignatureRequest) : Except Error Unit := do
  if !(request.components.all (applicable target)) then throw .invalidComponent
  if !(uniqueComponents request.components) then throw .duplicateComponent
  let keys := request.parameters.map Prod.fst
  if keys.eraseDups.length != keys.length ||
      !(request.parameters.all fun (k, v) => sfKey k && requestParameterValid k v) then
    throw .invalidMetadata

/- RFC text (verbatim):
RFC 9421 5.1:
  5.1.  The Accept-Signature Field

     The Accept-Signature field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more requested message signatures to be generated from message
     components of the target HTTP message.  Each member describes a
     single message signature.  The member's key is the label that
     uniquely identifies the requested message signature within the
     context of the target HTTP message.

     The member's value is the serialization of the desired covered
     components of the target message, including any allowed component
     metadata parameters, using the serialization process defined in
     Section 2.3:

     NOTE: '\' line wrapping per RFC 8792

     Accept-Signature: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       keyid="test-key-rsa-pss";created;tag="app-123"

     The list of component identifiers indicates the exact set of
     component identifiers to be included in the requested signature,
     including all applicable component parameters.

     The signature request MAY include signature metadata parameters that
     indicate desired behavior for the signer.  The following behavior is
     defined by this specification:

     created:  The signer is requested to generate and include a creation
        time.  This parameter has no associated value when sent as a
        signature request.

     expires:  The signer is requested to generate and include an
        expiration time.  This parameter has no associated value when sent
        as a signature request.

     nonce:  The signer is requested to include the value of this
        parameter as the signature nonce in the target signature.

     alg:  The signer is requested to use the indicated signature
        algorithm from the "HTTP Signature Algorithms" registry to create
        the target signature.

     keyid:  The signer is requested to use the indicated key material to
        create the target signature.

     tag:  The signer is requested to include the value of this parameter
        as the signature tag in the target signature.

RFC 9421 5.2:
  5.2.  Processing an Accept-Signature

     The receiver of an Accept-Signature field fulfills that header as
     follows:

     1.  Parse the field value as a Dictionary.

     2.  For each member of the Dictionary:

         2.1.  The key is taken as the label of the output signature as
               specified in Section 4.1.

         2.2.  Parse the value of the member to obtain the set of covered
               component identifiers.

         2.3.  Determine that the covered components are applicable to the
               target message.  If not, the process fails and returns an
               error.

         2.4.  Process the requested parameters, such as the signing
               algorithm and key material.  If any requested parameters
               cannot be fulfilled or if the requested parameters conflict
               with those deemed appropriate to the target message, the
               process fails and returns an error.

         2.5.  Select and generate any additional parameters necessary for
               completing the signature.

         2.6.  Create the HTTP message signature over the target message.

         2.7.  Create the Signature-Input and Signature field values, and
               associate them with the label.

     3.  Optionally create any additional Signature-Input and Signature
         field values, with unique labels not found in the Accept-
         Signature field.

     4.  Combine all labeled Signature-Input and Signature field values,
         and attach both fields to the target message.

     By this process, a signature applied to a target message MUST have
     the same label, MUST include the same set of covered components, MUST
     process all requested parameters, and MAY have additional parameters.

     The receiver of an Accept-Signature field MAY ignore any signature
     request that does not fit application parameters.

     The target message MAY include additional signatures not specified by
     the Accept-Signature field.  For example, to cover additional message
     components, the signer can create a second signature that includes
     the additional components as well as the signature output of the
     requested signature.
-/
/-- §5.1: Accept-Signature is a Dictionary whose member keys label the
    requested signatures uniquely and whose member values serialize the
    desired covered components as in §2.3. §5.2 step 1 parses it. -/
def parseAcceptSignature (target : TargetKind) (lines : List (List UInt8)) :
    Except Error (List (String × SignatureRequest)) := do
  let requests ← decodeFieldSection decodeRequest lines
  let labels := requests.map Prod.fst
  if !(labels.all sfKey) then throw .invalidLabel
  if labels.eraseDups.length != labels.length then throw .duplicateLabel
  requests.forM fun (_, request) => validateRequest target request
  return requests

/- States no RFC rule: the value of a named signature parameter. -/
def parameter (parameters : List (String × StructuredFields.Bare)) (name : String) :
    Option StructuredFields.Bare :=
  (parameters.find? fun entry => entry.1 == name).map Prod.snd

/- RFC text (verbatim):
RFC 9421 5.2:
  5.2.  Processing an Accept-Signature

     The receiver of an Accept-Signature field fulfills that header as
     follows:

     1.  Parse the field value as a Dictionary.

     2.  For each member of the Dictionary:

         2.1.  The key is taken as the label of the output signature as
               specified in Section 4.1.

         2.2.  Parse the value of the member to obtain the set of covered
               component identifiers.

         2.3.  Determine that the covered components are applicable to the
               target message.  If not, the process fails and returns an
               error.

         2.4.  Process the requested parameters, such as the signing
               algorithm and key material.  If any requested parameters
               cannot be fulfilled or if the requested parameters conflict
               with those deemed appropriate to the target message, the
               process fails and returns an error.

         2.5.  Select and generate any additional parameters necessary for
               completing the signature.

         2.6.  Create the HTTP message signature over the target message.

         2.7.  Create the Signature-Input and Signature field values, and
               associate them with the label.

     3.  Optionally create any additional Signature-Input and Signature
         field values, with unique labels not found in the Accept-
         Signature field.

     4.  Combine all labeled Signature-Input and Signature field values,
         and attach both fields to the target message.

     By this process, a signature applied to a target message MUST have
     the same label, MUST include the same set of covered components, MUST
     process all requested parameters, and MAY have additional parameters.

     The receiver of an Accept-Signature field MAY ignore any signature
     request that does not fit application parameters.

     The target message MAY include additional signatures not specified by
     the Accept-Signature field.  For example, to cover additional message
     components, the signer can create a second signature that includes
     the additional components as well as the signature output of the
     requested signature.
-/
/-- A signature the receiver of the field attached to the target message,
    with the key and algorithm it used. `keyid` is the identifier of the key
    material and `algorithm` the registry name of the algorithm, when they
    have one. -/
structure AttachedSignature where
  input : Input
  keyid : Option String := none
  algorithm : Option String := none
  deriving Repr, DecidableEq

/- RFC text (verbatim):
RFC 9421 2:
     Within a single list of covered components, each component identifier
     MUST occur only once.  One component identifier is distinct from
     another if the component name differs or if any of the parameters
     differ for the same component name.  Multiple component identifiers
     having the same component name MAY be included if they have
     parameters that make them distinct, such as "foo";bar and "foo";baz.
     The order of parameters MUST be preserved when processing a component
     identifier (such as when parsing during verification), but the order
     of parameters is not significant when comparing two component
     identifiers for equality checks.  That is to say, "foo";bar;baz
     cannot be in the same message as "foo";baz;bar, since these two
     component identifiers are equivalent, but a system processing one
     form is not allowed to transform it into the other form.
-/
/-- Two lists hold the same set of component identifiers (§2: parameter
    order does not distinguish identifiers). -/
def sameComponentSet (left right : List Component) : Bool :=
  left.all (fun c => right.any (sameComponent c)) &&
    right.all (fun c => left.any (sameComponent c))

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
def integerParameter (input : Input) (name : String) : Bool :=
  match parameter input.metadata name with
  | some (.integer _) => true
  | _ => false

/- RFC text (verbatim):
RFC 9421 5.2:
  5.2.  Processing an Accept-Signature

     The receiver of an Accept-Signature field fulfills that header as
     follows:

     1.  Parse the field value as a Dictionary.

     2.  For each member of the Dictionary:

         2.1.  The key is taken as the label of the output signature as
               specified in Section 4.1.

         2.2.  Parse the value of the member to obtain the set of covered
               component identifiers.

         2.3.  Determine that the covered components are applicable to the
               target message.  If not, the process fails and returns an
               error.

         2.4.  Process the requested parameters, such as the signing
               algorithm and key material.  If any requested parameters
               cannot be fulfilled or if the requested parameters conflict
               with those deemed appropriate to the target message, the
               process fails and returns an error.

         2.5.  Select and generate any additional parameters necessary for
               completing the signature.

         2.6.  Create the HTTP message signature over the target message.

         2.7.  Create the Signature-Input and Signature field values, and
               associate them with the label.

     3.  Optionally create any additional Signature-Input and Signature
         field values, with unique labels not found in the Accept-
         Signature field.

     4.  Combine all labeled Signature-Input and Signature field values,
         and attach both fields to the target message.

     By this process, a signature applied to a target message MUST have
     the same label, MUST include the same set of covered components, MUST
     process all requested parameters, and MAY have additional parameters.

     The receiver of an Accept-Signature field MAY ignore any signature
     request that does not fit application parameters.

     The target message MAY include additional signatures not specified by
     the Accept-Signature field.  For example, to cover additional message
     components, the signer can create a second signature that includes
     the additional components as well as the signature output of the
     requested signature.

RFC 9421 5.1:
  5.1.  The Accept-Signature Field

     The Accept-Signature field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more requested message signatures to be generated from message
     components of the target HTTP message.  Each member describes a
     single message signature.  The member's key is the label that
     uniquely identifies the requested message signature within the
     context of the target HTTP message.

     The member's value is the serialization of the desired covered
     components of the target message, including any allowed component
     metadata parameters, using the serialization process defined in
     Section 2.3:

     NOTE: '\' line wrapping per RFC 8792

     Accept-Signature: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       keyid="test-key-rsa-pss";created;tag="app-123"

     The list of component identifiers indicates the exact set of
     component identifiers to be included in the requested signature,
     including all applicable component parameters.

     The signature request MAY include signature metadata parameters that
     indicate desired behavior for the signer.  The following behavior is
     defined by this specification:

     created:  The signer is requested to generate and include a creation
        time.  This parameter has no associated value when sent as a
        signature request.

     expires:  The signer is requested to generate and include an
        expiration time.  This parameter has no associated value when sent
        as a signature request.

     nonce:  The signer is requested to include the value of this
        parameter as the signature nonce in the target signature.

     alg:  The signer is requested to use the indicated signature
        algorithm from the "HTTP Signature Algorithms" registry to create
        the target signature.

     keyid:  The signer is requested to use the indicated key material to
        create the target signature.

     tag:  The signer is requested to include the value of this parameter
        as the signature tag in the target signature.
-/
/-- §5.2: "a signature applied to a target message MUST have the same label,
    MUST include the same set of covered components, MUST process all
    requested parameters, and MAY have additional parameters." Processing a
    requested parameter is what §5.1 defines for it. -/
def fulfils (request : SignatureRequest) (attached : AttachedSignature) : Bool :=
  sameComponentSet request.components attached.input.components &&
    request.parameters.all fun (name, value) =>
      match name, value with
      | "created", _ => integerParameter attached.input "created"
      | "expires", _ => integerParameter attached.input "expires"
      | "nonce", requested => parameter attached.input.metadata "nonce" == some requested
      | "tag", requested => parameter attached.input.metadata "tag" == some requested
      | "alg", .string requested => attached.algorithm == some (String.ofList requested)
      | "keyid", .string requested => attached.keyid == some (String.ofList requested)
      | _, _ => true

/- RFC text (verbatim):
RFC 9421 5:
  5.  Requesting Signatures

     While a signer is free to attach a signature to a request or response
     without prompting, it is often desirable for a potential verifier to
     signal that it expects a signature from a potential signer using the
     Accept-Signature field.

     When the Accept-Signature field is sent in an HTTP request message,
     the field indicates that the client desires the server to sign the
     response using the identified parameters, and the target message is
     the response to this request.  All responses from resources that
     support such signature negotiation SHOULD either be uncacheable or
     contain a Vary header field that lists Accept-Signature, in order to
     prevent a cache from returning a response with a signature intended
     for a different request.

     When the Accept-Signature field is used in an HTTP response message,
     the field indicates that the server desires the client to sign its
     next request to the server with the identified parameters, and the
     target message is the client's next request.  The client can choose
     to also continue signing future requests to the same server in the
     same way.

     The target message of an Accept-Signature field MUST include all
     labeled signatures indicated in the Accept-Signature field, each
     covering the same identified components of the Accept-Signature
     field.

     The sender of an Accept-Signature field MUST include only identifiers
     that are appropriate for the type of the target message.  For
     example, if the target message is a request, the covered components
     cannot include the @status component identifier.

RFC 9421 5.2:
  5.2.  Processing an Accept-Signature

     The receiver of an Accept-Signature field fulfills that header as
     follows:

     1.  Parse the field value as a Dictionary.

     2.  For each member of the Dictionary:

         2.1.  The key is taken as the label of the output signature as
               specified in Section 4.1.

         2.2.  Parse the value of the member to obtain the set of covered
               component identifiers.

         2.3.  Determine that the covered components are applicable to the
               target message.  If not, the process fails and returns an
               error.

         2.4.  Process the requested parameters, such as the signing
               algorithm and key material.  If any requested parameters
               cannot be fulfilled or if the requested parameters conflict
               with those deemed appropriate to the target message, the
               process fails and returns an error.

         2.5.  Select and generate any additional parameters necessary for
               completing the signature.

         2.6.  Create the HTTP message signature over the target message.

         2.7.  Create the Signature-Input and Signature field values, and
               associate them with the label.

     3.  Optionally create any additional Signature-Input and Signature
         field values, with unique labels not found in the Accept-
         Signature field.

     4.  Combine all labeled Signature-Input and Signature field values,
         and attach both fields to the target message.

     By this process, a signature applied to a target message MUST have
     the same label, MUST include the same set of covered components, MUST
     process all requested parameters, and MAY have additional parameters.

     The receiver of an Accept-Signature field MAY ignore any signature
     request that does not fit application parameters.

     The target message MAY include additional signatures not specified by
     the Accept-Signature field.  For example, to cover additional message
     components, the signer can create a second signature that includes
     the additional components as well as the signature output of the
     requested signature.
-/
/-- §5: "The target message of an Accept-Signature field MUST include all
    labeled signatures indicated in the Accept-Signature field, each covering
    the same identified components of the Accept-Signature field." The target
    message may carry further signatures under other labels (§5.2 step 3). -/
def acceptSignatureFulfilled (requests : List (String × SignatureRequest))
    (attached : List (String × AttachedSignature)) : Bool :=
  requests.all fun (label, request) =>
    match attached.find? fun entry => entry.1 == label with
    | some (_, signature) => fulfils request signature
    | none => false

/-- A further signature under a label no request uses does not affect
    fulfilment (§5.2 step 3). -/
theorem acceptSignatureFulfilled_additional (requests : List (String × SignatureRequest))
    (attached : List (String × AttachedSignature)) (label : String) (extra : AttachedSignature)
    (unused : ∀ request ∈ requests, request.1 ≠ label)
    (fulfilled : acceptSignatureFulfilled requests attached = true) :
    acceptSignatureFulfilled requests (attached ++ [(label, extra)]) = true := by
  simp only [acceptSignatureFulfilled, List.all_eq_true] at fulfilled ⊢
  intro request member
  have before := fulfilled request member
  have other : ((label, extra).1 == request.1) = false := by
    simpa using fun same : label = request.1 => unused request member same.symm
  cases found : attached.find? (fun entry => entry.1 == request.1) with
  | none => simp [found] at before
  | some entry =>
    rw [List.find?_append, found]
    simpa [found] using before

end SignatureBase
