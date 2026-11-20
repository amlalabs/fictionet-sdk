module

public import SignatureBase

@[expose] public section

/-! RFC 9421 §5, requesting signatures with the Accept-Signature field. -/

namespace SignatureBase

/-- One member of Accept-Signature (§5.1): the desired covered components
    with their parameters, and the requested signature metadata parameters. -/
structure SignatureRequest where
  components : List Component
  parameters : List (String × StructuredFields.Bare) := []
  deriving Repr, DecidableEq

/-- §5.1: `created` and `expires` have "no associated value when sent as a
    signature request", which RFC 9651 §3.1.2 reads as Boolean true. `nonce`,
    `alg`, `keyid` and `tag` carry the String the signer is asked to use. -/
def requestParameterValid (name : String) (value : StructuredFields.Bare) : Bool :=
  let defined := if ["created", "expires"].contains name then value == .boolean true
    else if ["nonce", "alg", "keyid", "tag"].contains name then
      match value with | .string _ => true | _ => false
    else true
  defined && (StructuredFields.serializeBare value).isSome

/-- The type of the target message of an Accept-Signature field (§5): the
    response to the request that carries the field, or the client's next
    request after the response that carries it. -/
inductive TargetKind where
  | request | response
  deriving Repr, DecidableEq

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

def decodeRequest (member : StructuredFields.Member) : Except Error SignatureRequest := do
  let .inner items params := member | throw .malformedField
  return ⟨← items.mapM decodeComponent, params.map fun (k, v) => (String.ofList k, v)⟩

/-- §5.2 steps 2.2 and 2.3 for one member, and the parameter forms of §5.1. -/
def validateRequest (target : TargetKind) (request : SignatureRequest) : Except Error Unit := do
  if !(request.components.all (applicable target)) then throw .invalidComponent
  if !(uniqueComponents request.components) then throw .duplicateComponent
  let keys := request.parameters.map Prod.fst
  if keys.eraseDups.length != keys.length ||
      !(request.parameters.all fun (k, v) => sfKey k && requestParameterValid k v) then
    throw .invalidMetadata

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

def parameter (parameters : List (String × StructuredFields.Bare)) (name : String) :
    Option StructuredFields.Bare :=
  (parameters.find? fun entry => entry.1 == name).map Prod.snd

/-- A signature the receiver of the field attached to the target message,
    with the key and algorithm it used. `keyid` is the identifier of the key
    material and `algorithm` the registry name of the algorithm, when they
    have one. -/
structure AttachedSignature where
  input : Input
  keyid : Option String := none
  algorithm : Option String := none
  deriving Repr, DecidableEq

/-- Two lists hold the same set of component identifiers (§2: parameter
    order does not distinguish identifiers). -/
def sameComponentSet (left right : List Component) : Bool :=
  left.all (fun c => right.any (sameComponent c)) &&
    right.all (fun c => left.any (sameComponent c))

def integerParameter (input : Input) (name : String) : Bool :=
  match parameter input.metadata name with
  | some (.integer _) => true
  | _ => false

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
