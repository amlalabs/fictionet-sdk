module

public import AAuth.Trace

namespace AAuth.Examples

public abbrev fixture : Formats := ⟨Name, List Name, Key × List Name, List Name, Name⟩

/- States no RFC rule: test value or test helper. -/
private def provider : Name := 10
/- States no RFC rule: test value or test helper. -/
private def personServer : Name := 20
public def resource : Name := 30
public def sender : Key := ⟨40, .ed25519⟩
public def otherSender : Key := ⟨41, .ed25519⟩
/- States no RFC rule: test value or test helper. -/
private def serverKey : Key := ⟨42, .ed25519⟩
/- States no RFC rule: test value or test helper. -/
private def providerKey : Key := ⟨43, .ed25519⟩
/- States no RFC rule: test value or test helper. -/
private def resourceKey : Key := ⟨44, .ed25519⟩
/- States no RFC rule: test value or test helper. -/
private def identity : Identity := ⟨personServer, 50, none, none⟩

/- States no RFC rule: test value or test helper. -/
private def classRef : R3Ref := ⟨60, 61⟩
/- States no RFC rule: test value or test helper. -/
public def callRef : R3Ref := ⟨62, 63⟩
/- States no RFC rule: test value or test helper. -/
private def call : Call fixture := ⟨⟨70, 71⟩, 72⟩
/- States no RFC rule: test value or test helper. -/
private def classOps : OperationSet := ⟨70, [71]⟩
/- States no RFC rule: test value or test helper. -/
private def invokeEndpoint : Target := ⟨resource, 80⟩
/- States no RFC rule: test value or test helper. -/
public def profile : Profile :=
  { limits := { entries := 4, operations := 4, components := 8, retryAfter := 2 }
    personServer
    resource
    agentProvider := provider
    authEndpoint := ⟨personServer, 81⟩
    authorizationEndpoint := ⟨resource, 82⟩
    revokeEndpoint := ⟨resource, 83⟩
    personRevokeEndpoint := some ⟨personServer, 84⟩
    classReference := some classRef }

-- These envelopes are transparent comparisons of finite fixture data.
-- They provide no secrecy or resistance to forgery.
/- States no RFC rule: test value or test helper. -/
private def optional (value : Option Name) : List Name :=
  match value with
  | none => [0]
  | some v => [1, v]

/- States no RFC rule: test value or test helper. -/
private def algorithmCode : Algorithm → List Name
  | .ed25519 => [1]
  | .es256 => [2]
  | .other n => [3, n]
  | .prohibited => [4]

/- States no RFC rule: test value or test helper. -/
private def kindCode : TokenKind → Name
  | .agent => 1
  | .person => 2
  | .resource => 3
  | .auth => 4

/- States no RFC rule: test value or test helper. -/
private def metadataCode : Metadata → Name
  | .agent => 1
  | .person => 2
  | .resource => 3
  | .access => 4

/- States no RFC rule: test value or test helper. -/
private def keyFields (k : Key) : List Name := k.id :: algorithmCode k.algorithm

/- States no RFC rule: test value or test helper. -/
private def commonFields (c : Common) : List Name :=
  [kindCode c.typ, metadataCode c.dwk, c.kid, c.iss, c.jti, c.iat, c.exp] ++
    algorithmCode c.alg

/- States no RFC rule: test value or test helper. -/
private def identityFields (i : Identity) : List Name :=
  [i.ps, i.sub] ++ optional i.mission ++ optional i.tenant

/- States no RFC rule: test value or test helper. -/
private def boundFields (b : Bound) : List Name :=
  [b.aud] ++ keyFields b.key ++ identityFields b.identity

/- States no RFC rule: test value or test helper. -/
private def referenceFields (reference : R3Ref) : List Name :=
  [reference.uri, reference.digest]

/- States no RFC rule: test value or test helper. -/
private def setFields (s : OperationSet) : List Name :=
  [s.vocabulary, UInt64.ofNat s.operations.length] ++ s.operations

/- States no RFC rule: test value or test helper. -/
private def grantFields (g : Grant) : List Name :=
  referenceFields g.reference ++ setFields g.granted ++
    (match g.perCall with | none => [0] | some s => 1 :: setFields s)

/- States no RFC rule: test value or test helper. -/
private def claimsFields (claims : Claims fixture) : List Name :=
  commonFields claims.common ++
    match claims with
    | .agent c => c.sub :: (keyFields c.key ++ optional c.ps)
    | .person c => boundFields c.bound
    | .resource c =>
      [c.aud, c.presentedJti, c.agentJkt] ++ identityFields c.identity ++
        optional c.scope ++ optional c.account ++ optional c.loginHint ++
        (match c.r3 with | none => [0] | some r => 1 :: referenceFields r)
    | .auth c =>
      boundFields c.bound ++ optional c.scope ++ optional c.account ++
        (match c.grant with | none => [0] | some g => 1 :: grantFields g)

/- States no RFC rule: test value or test helper. -/
private def fixtureToken (claims : Claims fixture) : Jwt fixture := ⟨claims, claimsFields claims⟩

/- States no RFC rule: test value or test helper. -/
private def frame (fields : List Name) : List Name := UInt64.ofNat fields.length :: fields

/- States no RFC rule: test value or test helper. -/
private def issueFields (i : Issue fixture) : List Name :=
  frame i.challenge.jose ++ frame i.presented.jose ++ optional i.justification ++ optional i.loginHint

/- States no RFC rule: test value or test helper. -/
private def callFields (c : Call fixture) : List Name :=
  [c.operation.vocabulary, c.operation.id, c.parameters]

/- States no RFC rule: test value or test helper. -/
private def bodyFields : Body fixture → List Name
  | .authorize scope account => 1 :: (optional scope ++ optional account)
  | .authorizeOperations operations scope account =>
    8 :: frame (setFields operations) ++ optional scope ++ optional account
  | .invoke c => 2 :: callFields c
  | .resourcePoll id => [3, id]
  | .fetch id => [4, id]
  | .issue issue => 5 :: issueFields issue
  | .personPoll id => [6, id]
  | .revoke r => [7, r.jti, r.exp]

/- States no RFC rule: test value or test helper. -/
private def methodFields : Method → List Name
  | .get => [1]
  | .post => [2]
  | .other name => [3, name]

/- States no RFC rule: test value or test helper. -/
private def componentFields : Component → List Name
  | .method => [1]
  | .authority => [2]
  | .path => [3]
  | .signatureKey => [4]
  | .contentDigest => [5]
  | .contentType => [6]
  | .query => [7]
  | .extra id => [8, id]

/- States no RFC rule: test value or test helper. -/
private def signatureKeyFields : SignatureKey fixture → List Name
  | .jwt token => 1 :: frame token.jose
  | .server id metadata kid => [2, id, metadataCode metadata, kid]
  | .unsupported scheme => [3, scheme]

/- States no RFC rule: test value or test helper. -/
private def signatureFields (s : SignatureInput fixture) (r : Request fixture) : List Name :=
  [s.created, r.target.authority, r.target.path] ++ methodFields r.method ++
    optional r.query ++ optional s.keyid ++ optional s.expires ++ frame (s.covered.flatMap componentFields) ++
    frame (signatureKeyFields s.key) ++
    (match r.rawBody with | none => [0] | some bytes => 1 :: frame bytes) ++ bodyFields r.body

/- States no RFC rule: test value or test helper. -/
private def signed (key : Key) (now : Time) (label : SignatureKey fixture)
    (r : Request fixture) : SignatureInput fixture :=
  let covered := requiredComponents ++ (if r.rawBody.isSome then [.contentDigest, .contentType] else [])
  let input : SignatureInput fixture := ⟨now, covered, label, none, (key, []), none⟩
  { input with signature := (key, signatureFields input r) }

/- States no RFC rule: test value or test helper. -/
private def authenticHttp (key : Key) (r : Request fixture) : Prop :=
  match r.signature with
  | none => False
  | some s => s.signature = (key, signatureFields s r)

/- States no RFC rule: test value or test helper. -/
private def authenticBody (r : Request fixture) : Prop :=
  r.rawBody = some (match r.body with | .issue issue => issueFields issue | body => bodyFields body)

/- States no RFC rule: test value or test helper. -/
private def canonicalClass : Document fixture :=
  ⟨classRef, setFields classOps, .class classOps⟩

/- States no RFC rule: test value or test helper. -/
private def canonicalCall : Document fixture :=
  ⟨callRef, callFields call, .proposal call⟩

/- States no RFC rule: test value or test helper. -/
private def validDocument (d : Document fixture) : Prop :=
  match d.description with
  | .class ops => d.reference = classRef ∧ d.bytes = canonicalClass.bytes ∧ d.bytes = setFields ops
  | .proposal c => d.reference = callRef ∧ d.bytes = canonicalCall.bytes ∧ d.bytes = callFields c
  | .release .. => False

-- The characters the fixture's interned names stand for. The three servers
-- have §11.1.1 server identifiers and the agent's `sub` is an §5.2 agent
-- identifier in the agent provider's domain. Every other name is no identifier.
/- States no RFC rule: test value or test helper. -/
private def nameText (name : Name) : Text :=
  if name = provider then "https://provider.example".toList
  else if name = personServer then "https://ps.example".toList
  else if name = resource then "https://resource.example".toList
  else if name = 102 then "aauth:assistant@provider.example".toList
  else []

-- Every fixture key is an Ed25519 key whose JWK says so (RFC 8037 §2).
/- States no RFC rule: test value or test helper. -/
private def ed25519Jwk : Jwk :=
  ⟨some "Ed25519".toList, "OKP".toList, some "Ed25519".toList⟩

/- States no RFC rule: test value or test helper. -/
public def interface : Interface fixture :=
  { text := nameText
    jwk := fun _ => ed25519Jwk
    joseProhibited := fun _ => false
    registeredAlgorithm := fun _ => 0
    otherAgrees := fun _ => false
    decodes := fun k => k = sender ∨ k = otherSender ∨ k = serverKey ∨ k = providerKey ∨ k = resourceKey
    decodesOK := fun _ => inferInstance
    supports := fun a => a = .ed25519
    supportsAlgorithm := fun _ => inferInstance
    authenticJwt := fun j => j.jose = claimsFields j.claims
    jwtOK := fun _ => inferInstance
    joseEq := inferInstance
    authenticHttp
    httpOK := fun k r => by unfold authenticHttp; split <;> infer_instance
    authenticBody
    bodyOK := fun _ => by unfold authenticBody; infer_instance
    actorKey := fun id metadata kid =>
      if id = personServer ∧ metadata = .person ∧ kid = serverKey.id then some serverKey
      else if id = provider ∧ metadata = .agent ∧ kid = providerKey.id then some providerKey
      else if id = resource ∧ metadata = .resource ∧ kid = resourceKey.id then some resourceKey
      else none
    thumbprint := Key.id
    signedResource := fun c => claimsFields (.resource c)
    signedAuth := fun c => claimsFields (.auth c)
    loadDocument := fun reference =>
      if reference = classRef then some canonicalClass
      else if reference = callRef then some canonicalCall else none
    createProposal := fun c =>
      if callFields c = canonicalCall.bytes then some canonicalCall else none
    validDocument
    documentOK := fun d => by unfold validDocument; split <;> infer_instance
    sameParameters := fun a b => a.parameters = b.parameters
    parametersOK := fun _ _ => inferInstance
    scopeAllows := fun scope operation => scope = operation.vocabulary
    scopeOK := fun _ _ => inferInstance
    consent := fun _ _ => .approve
    classGrant := fun ops => ⟨classRef, ⟨ops.vocabulary, []⟩, some ops⟩
    execute := fun c => c.parameters }

/- States no RFC rule: test value or test helper. -/
private def agentToken : Jwt fixture :=
  fixtureToken (.agent
    ⟨⟨.agent, .agent, .ed25519, 100, provider, 101, 0, 600⟩, 102, sender, some personServer⟩)

public def personToken (aud : Name := resource) : Jwt fixture :=
  fixtureToken (.person ⟨⟨.person, .person, .ed25519, 110, personServer, 111, 0, 500⟩,
    ⟨aud, sender, identity⟩⟩)

public def config (key : Key := sender) : AgentConfig fixture :=
  ⟨key, agentToken, fun now token req => some (signed key now (.jwt token) req), issueFields⟩

/- States no RFC rule: test value or test helper. -/
public def withResourceFetch (state : Resource fixture profile) (now : Time)
    (api : Interface fixture := interface) : Interface fixture :=
  api.withResourceFetch profile state now fun created request =>
    some (signed serverKey created (.server personServer .person serverKey.id) request)

/- States no RFC rule: test value or test helper. -/
private def classAuthorization (person : Jwt fixture := personToken resource) :
    Except Error (AgentState fixture × Jwt fixture) := do
  let (awaitResource, .resource request) ←
    agentStart profile interface (config sender) 10 .idle profile.authorizationEndpoint
      person (.authorizeOperations classOps none none) | throw .invalidInput
  let (_, challenge) := Resource.step profile interface {} ⟨10, 120, 121, 0⟩ request
  let (awaitPerson, some (.person issue)) ←
    agentResourceReply profile interface (config sender) 11 awaitResource challenge
      | throw .invalidInput
  let (_, issued) :=
    PersonServer.step profile (withResourceFetch {} 11) {} ⟨11, 122, 110, 0⟩ issue
  let (state, none) ← agentPersonReply profile interface (config sender) 12 awaitPerson issued
    | throw .invalidInput
  let .authorized token := state | throw .missingGrant
  return (state, token)

public def classChallengeOnInvocation : Except Error Name := do
  let (waiting, .resource initial) ← agentStart profile interface (config sender) 10 .idle
    invokeEndpoint (personToken resource) (.invoke call) | throw .invalidInput
  let (resourceState, challenge) := Resource.step profile interface {} ⟨10, 120, 121, 0⟩ initial
  let (awaiting, some (.person issue)) ← agentResourceReply profile interface (config sender)
    11 waiting challenge | throw .invalidInput
  let (_, issued) := PersonServer.step profile (withResourceFetch resourceState 11) {}
    ⟨11, 122, 110, 0⟩ issue
  let (_, some (.resource retry)) ← agentPersonReply profile interface (config sender) 12
    awaiting issued | throw .invalidInput
  let (_, .challenge _ (some pending)) :=
    Resource.step profile interface resourceState ⟨12, 123, 121, 124⟩ retry
    | throw .invalidInput
  return pending.location

set_option maxRecDepth 4096 in
public theorem person_call_challenges_then_holds : classChallengeOnInvocation = .ok 124 := by rfl

/- States no RFC rule: test value or test helper. -/
public structure Prepared where
  resourceState : Resource fixture profile
  grant : Jwt fixture
  request : Request fixture
  agentState : AgentState fixture

/- States no RFC rule: test value or test helper. -/
public def beginPerCall (delivery : Delivery) (api : Interface fixture := interface)
    (person : Jwt fixture := personToken resource) :
    Except Error (Resource fixture profile × AgentState fixture × Request fixture) := do
  let (authorized, classToken) ← classAuthorization person
  let (awaitResource, .resource invoke) ←
    agentStart profile interface (config sender) 20 authorized invokeEndpoint classToken
      (.invoke call) | throw .invalidInput
  let resourceApi := {api with chooseDelivery := fun _ => delivery}
  let (resourceState, challenge) :=
    Resource.step profile resourceApi {} ⟨20, 130, 121, 131⟩ invoke
  let (awaitPerson, some (.person issue)) ←
    agentResourceReply profile interface (config sender) 21 awaitResource challenge
      | throw .invalidInput
  return (resourceState, awaitPerson, issue)

public def unsignedProposalFetch : Except Error Error := do
  let (resourceState, _, issue) ← beginPerCall .hold202
  let api := interface.withResourceFetch profile resourceState 21 (fun _ _ => none)
  let (after, .failed reason) := PersonServer.step profile api {} ⟨21, 0, 110, 132⟩ issue
    | throw .invalidInput
  if !after.approvals.rows.isEmpty then throw .invalidInput
  return reason

set_option maxRecDepth 4096 in
public theorem unsigned_proposal_fetch_does_not_queue_approval :
    unsignedProposalFetch = .ok .invalidDocument := by rfl

public def repeatResourceTokenRequest : Except Error (Name × Name) := do
  let (resourceState, awaitPerson, issue) ← beginPerCall .hold202
  let (queued, .pending first) := PersonServer.step profile (withResourceFetch resourceState 21) {}
    ⟨21, 0, 110, 132⟩ issue | throw .invalidInput
  let (waiting, none) ← agentPersonReply profile interface (config sender) 22 awaitPerson
    (.pending first) | throw .invalidInput
  let (_, some (.person poll)) ← agentPoll (config sender) 24 waiting | throw .invalidInput
  let approved := queued.decide 23 first.location .approve
  let (retired, .issued _ _ _) := PersonServer.step profile interface approved
    ⟨24, 133, 110, 0⟩ poll | throw .missingGrant
  let (_, .pending second) := PersonServer.step profile (withResourceFetch resourceState 25)
    retired ⟨25, 0, 110, 134⟩ issue | throw .invalidInput
  return (first.location, second.location)

set_option maxRecDepth 4096 in
public theorem redeemed_resource_token_can_queue_another_approval :
    repeatResourceTokenRequest = .ok (132, 134) := by rfl

/- States no RFC rule: test value or test helper. -/
public def prepare (delivery : Delivery) (api : Interface fixture := interface) :
    Except Error Prepared := do
  let (resourceState, awaitPerson, issue) ← beginPerCall delivery api
  let (personState, pending) :=
    PersonServer.step profile (withResourceFetch resourceState 21 api) {} ⟨21, 0, 110, 132⟩ issue
  let (waitPerson, none) ← agentPersonReply profile interface (config sender) 22 awaitPerson pending
    | throw .invalidInput
  let (afterPoll, some (.person poll)) ← agentPoll (config sender) 24 waitPerson
    | throw .invalidInput
  let approved := personState.decide 23 132 .approve
  let (_, issued) := PersonServer.step profile api approved ⟨24, 133, 110, 0⟩ poll
  let .issued grant _ (some audit) := issued | throw .missingGrant
  if audit.reference ≠ callRef then throw .invalidDocument
  let (next, outbound) ← agentPersonReply profile interface (config sender) 25 afterPoll issued
  match next, outbound with
  | state, some (.resource request) => return ⟨resourceState, grant, request, state⟩
  | state, none =>
    let (completionState, some (.resource request)) ← agentPoll (config sender) 27 state
      | throw .invalidInput
    return ⟨resourceState, grant, request, completionState⟩
  | _, _ => throw .invalidInput

public def execute (delivery : Delivery) : Except Error Result := do
  let p ← prepare delivery
  let (_, reply) := Resource.step profile interface p.resourceState ⟨27, 0, 0, 0⟩ p.request
  let (.complete result, none) ← agentResourceReply profile interface (config sender) 27 p.agentState reply
    | throw .invalidInput
  return result

set_option maxRecDepth 4096 in
public theorem held_call_executes : execute .hold202 = .ok (.executed 72) := by rfl

set_option maxRecDepth 4096 in
public theorem retried_call_executes : execute .retry401 = .ok (.executed 72) := by rfl

/- States no RFC rule: test value or test helper. -/
private def requestError (r : Resource fixture profile) (now : Time) (request : Request fixture)
    (api : Interface fixture := interface) : Except Error Unit :=
  match (Resource.step profile api r ⟨now, 0, 0, 0⟩ request).2 with
  | .failed error => .error error
  | _ => .ok ()

public def agentStartError (now : Time) (cfg : AgentConfig fixture) (token : Jwt fixture) :
    Except Error Unit :=
  (agentStart profile interface cfg now .idle profile.authorizationEndpoint token
    (.authorize none none)).map fun _ => ()

public theorem expired_person_token : agentStartError 500 (config sender) (personToken resource) =
    .error .expiredJwt := by rfl

public theorem wrong_token_audience : agentStartError 10 (config sender) (personToken 31) =
    .error .wrongAudience := by rfl

public theorem wrong_token_key : agentStartError 10 (config otherSender) (personToken resource) =
    .error .wrongKey := by rfl

-- §6.5.1: the resource "MUST answer repeats of the same token from that result".
-- A second presentation of the executed grant gets the retained result; the
-- call is not executed again.
public def replay : Except Error Result := do
  let p ← prepare .hold202
  let (completed, first) := Resource.step profile interface p.resourceState ⟨27, 0, 0, 0⟩ p.request
  let .result (.executed _) := first | throw .invalidInput
  let fresh ← signAgentRequest (config sender) 28 p.grant p.request
  match (Resource.step profile interface completed ⟨28, 0, 0, 0⟩ fresh).2 with
  | .result result => return result
  | .failed error => throw error
  | _ => throw .invalidInput

set_option maxRecDepth 4096 in
public theorem replayed_grant_is_answered_from_retained_result :
    replay = .ok (.retained 72) := by rfl

/- States no RFC rule: test value or test helper. -/
private def retainedPresentation (delivery : Delivery)
    (selectToken : Jwt fixture → Except Error (Jwt fixture)) : Except Error Result := do
  let p ← prepare delivery
  let (completed, first) := Resource.step profile interface p.resourceState ⟨27, 0, 0, 0⟩ p.request
  let .result (.executed _) := first | throw .invalidInput
  let token ← selectToken p.grant
  let fresh ← signAgentRequest (config sender) 28 token p.request
  let .auth _ ← validateResourceCredential profile interface completed 28 fresh token
    | throw .invalidJwt
  match (Resource.step profile interface completed ⟨28, 0, 0, 0⟩ fresh).2 with
  | .result result => return result
  | .failed error => throw error
  | _ => throw .invalidInput

public def retainedReplay (delivery : Delivery) : Except Error Result :=
  retainedPresentation delivery pure

set_option maxRecDepth 4096 in
public theorem held_grant_replay_returns_result : retainedReplay .hold202 = .ok (.retained 72) := by rfl

set_option maxRecDepth 4096 in
public theorem retried_grant_replay_returns_result : retainedReplay .retry401 = .ok (.retained 72) := by rfl

public def retainedWithReusedJti (delivery : Delivery) : Except Error Result :=
  retainedPresentation delivery fun original => do
    let .auth claims := original.claims | throw .invalidJwt
    let changed := {claims with common := {claims.common with iat := 25}}
    let second := fixtureToken (.auth changed)
    if changed.common.ref ≠ claims.common.ref ∨ original.jose = second.jose then throw .invalidJwt
    return second

set_option maxRecDepth 4096 in
public theorem distinct_token_with_same_jti_cannot_recover_result :
    retainedWithReusedJti .hold202 = .error .gone ∧
    retainedWithReusedJti .retry401 = .error .gone := by
  exact ⟨rfl, rfl⟩

public def replayAfterRetention : Except Error Unit := do
  let prepared ← prepare .retry401
  let (completed, .result (.executed _)) :=
    prepared.resourceState.step profile interface ⟨27, 0, 0, 0⟩ prepared.request
    | throw .invalidInput
  let unrelated := {prepared.request with signature := none}
  let later ← Servers.run profile interface {now := 27, resource := completed}
    [(⟨88, 0, 0, 0⟩, .tick), (⟨89, 0, 0, 0⟩, .deliver (.resource unrelated))]
  let fresh ← signAgentRequest (config sender) 90 prepared.grant prepared.request
  let token ← jwtKey fresh
  let .auth _ ← validateResourceCredential profile interface later.resource 90 fresh token
    | throw .invalidJwt
  match (later.resource.step profile interface ⟨90, 0, 0, 0⟩ fresh).2 with
  | .failed error => throw error
  | _ => pure ()

set_option maxRecDepth 4096 in
public theorem replay_stays_consumed_after_result_retention : replayAfterRetention = .error .gone := by rfl

public def latePoll : Except Error Unit := do
  let p ← prepare .hold202
  let first ← signAgentRequest (config sender) 320 p.grant p.request
  let (expired, .failed .pendingExpired) :=
    Resource.step profile interface p.resourceState ⟨320, 0, 0, 0⟩ first
    | throw .invalidInput
  let next ← signAgentRequest (config sender) 321 p.grant p.request
  requestError expired 321 next

set_option maxRecDepth 4096 in
public theorem expired_pending_url_retires : latePoll = .error .gone := by rfl

public def revocation : Except Error Unit := do
  let p ← prepare .hold202
  let grant := p.grant.claims.common
  let body : Body fixture := .revoke ⟨grant.jti, grant.exp⟩
  let unsigned : Request fixture := ⟨.post, profile.revokeEndpoint, none, some (bodyFields body), none, body⟩
  let request := { unsigned with signature := some (signed serverKey 26
    (.server personServer .person serverKey.id) unsigned) }
  let (updated, .revoked) := Resource.step profile interface p.resourceState ⟨26, 0, 0, 0⟩ request
    | throw .invalidInput
  requestError updated 27 p.request

set_option maxRecDepth 4096 in
public theorem resource_rejects_revoked_grant : revocation = .error .revokedJwt := by rfl

public def wrongParameters : Except Error Unit := do
  let p ← prepare .retry401
  let different := {call with parameters := 73}
  let changed := {p.request with body := .invoke different}
  let request ← signAgentRequest (config sender) 27 p.grant changed
  requestError p.resourceState 27 request

set_option maxRecDepth 4096 in
public theorem retry_rejects_different_parameters : wrongParameters = .error .badParameters := by rfl

-- The marker stands for a digest-valued parameter in the approved proposal.
-- The fixture's inline equality deliberately identifies 72 and 73, but the
-- digest marker for 72 accepts only the original representation.
/- States no RFC rule: test value or test helper. -/
private def digestProposal : Document fixture :=
  let proposed := {call with parameters := 74}
  ⟨callRef, callFields proposed, .proposal proposed⟩

/- States no RFC rule: test value or test helper. -/
private def digestParameters (actual proposed : Call fixture) : Prop :=
  if proposed.parameters = 74 then actual.parameters = 72
  else actual.parameters = proposed.parameters ∨
    (actual.parameters = 73 ∧ proposed.parameters = 72)

/- States no RFC rule: test value or test helper. -/
private def digestFixture : Interface fixture :=
  { interface with
    createProposal := fun _ => some digestProposal
    validDocument := fun d => d.reference = digestProposal.reference ∧ d.bytes = digestProposal.bytes
    documentOK := fun _ => inferInstance
    sameParameters := digestParameters
    parametersOK := fun _ _ => by unfold digestParameters; infer_instance }

public def retryAgainstDigestProposal (parameters : Name) : Except Error Unit := do
  let prepared ← prepare .retry401 digestFixture
  let changed := {prepared.request with body := .invoke {call with parameters}}
  let request ← signAgentRequest (config sender) 27 prepared.grant changed
  requestError prepared.resourceState 27 request digestFixture

set_option maxRecDepth 4096 in
public theorem retry_checks_the_approved_proposal :
    retryAgainstDigestProposal 72 = .ok () ∧
      retryAgainstDigestProposal 73 = .error .badParameters := by
  exact ⟨rfl, rfl⟩

public def checkExpiredGrant : Except Error Unit := do
  let p ← prepare .hold202
  let expiry := p.grant.claims.common.exp
  let poll ← signAgentRequest (config sender) expiry p.grant p.request
  requestError p.resourceState expiry poll

set_option maxRecDepth 4096 in
public theorem resource_rejects_grant_at_expiry : checkExpiredGrant = .error .expiredJwt := by rfl

public def checkWrongAudience : Except Error Unit := do
  let p ← prepare .hold202
  let .auth original := p.grant.claims | throw .invalidJwt
  let claims := { original with bound := { original.bound with aud := 31 } }
  let token := fixtureToken (.auth claims)
  let poll ← signAgentRequest (config sender) 27 token p.request
  requestError p.resourceState 27 poll

set_option maxRecDepth 4096 in
public theorem resource_rejects_grant_for_other_audience : checkWrongAudience = .error .wrongAudience := by rfl

public def checkWrongSigningKey : Except Error Unit := do
  let p ← prepare .hold202
  let poll ← signAgentRequest (config otherSender) 27 p.grant p.request
  requestError p.resourceState 27 poll

set_option maxRecDepth 4096 in
public theorem resource_rejects_wrong_grant_proof_key : checkWrongSigningKey = .error .invalidSignature := by rfl

public def revokedAgentRequest : Except Error Unit := do
  let (resourceState, _, issue) ← beginPerCall .hold202
  let agent := agentToken.claims.common
  let some target := profile.personRevokeEndpoint | throw .invalidInput
  let body : Body fixture := .revoke ⟨agent.jti, agent.exp⟩
  let unsigned : Request fixture := ⟨.post, target, none, some (bodyFields body), none, body⟩
  let notice := { unsigned with signature := some (signed providerKey 21
    (.server provider .agent providerKey.id) unsigned) }
  let (revoked, .revoked) := PersonServer.step profile interface {} {now := 21} notice
    | throw .invalidInput
  let (_, .failed error) :=
    PersonServer.step profile (withResourceFetch resourceState 21) revoked {now := 21} issue
    | throw .invalidInput
  throw error

set_option maxRecDepth 4096 in
public theorem person_server_rejects_revoked_agent : revokedAgentRequest = .error .revokedJwt := by rfl

public def withdrawnApproval (cause : Withdrawal) : Except Error (Error × Error) := do
  let (resourceState, awaitPerson, issue) ← beginPerCall .hold202
  let .agent agent := agentToken.claims | throw .invalidJwt
  let starting := {agent.common with jti := 201, exp := 23}
  let shortLived := fixtureToken (.agent {agent with common := starting})
  let issue ← signAgentRequest (config sender) 21 shortLived issue
  let (queued, pending) := PersonServer.step profile (withResourceFetch resourceState 21) {}
    ⟨21, 0, 110, 132⟩ issue
  let (waiting, none) ← agentPersonReply profile interface (config sender) 22 awaitPerson pending
    | throw .invalidInput
  let .issue request := issue.body | throw .invalidInput
  let (id, metadata, key, revoked) := match cause with
    | .agentToken => (provider, Metadata.agent, providerKey, starting)
    | .resourceToken => (resource, Metadata.resource, resourceKey, request.challenge.claims.common)
  let some target := profile.personRevokeEndpoint | throw .invalidInput
  let body : Body fixture := .revoke ⟨revoked.jti, revoked.exp⟩
  let unsigned : Request fixture := ⟨.post, target, none, some (bodyFields body), none, body⟩
  let notice := { unsigned with signature := some (signed key 22 (.server id metadata key.id) unsigned) }
  let approved := queued.decide 22 132 .approve
  let (withdrawn, .revoked) := PersonServer.step profile interface approved {now := 22} notice
    | throw .invalidInput
  let (_, some (.person poll)) ← agentPoll (config sender) 24 waiting | throw .invalidInput
  let (retired, .failed reason) := PersonServer.step profile interface withdrawn {now := 24} poll
    | throw .invalidInput
  let (_, .failed again) := PersonServer.step profile interface retired {now := 25} poll
    | throw .invalidInput
  return (reason, again)

set_option maxRecDepth 4096 in
public theorem renewed_agent_cannot_redeem_withdrawn_approval :
    withdrawnApproval .agentToken = .ok (.revokedAgentToken, .gone) := by rfl

set_option maxRecDepth 4096 in
public theorem withdrawn_resource_challenge_retires_pending_approval :
    withdrawnApproval .resourceToken = .ok (.revokedResourceToken, .gone) := by rfl

public def expiredResourceChallenge : Except Error Error := do
  let (resourceState, _, issue) ← beginPerCall .hold202
  let delayed ← signAgentRequest (config sender) 320 agentToken issue
  let (_, .failed error) :=
    PersonServer.step profile (withResourceFetch resourceState 320) {} {now := 320} delayed
    | throw .invalidInput
  return error

public def expiredChallengeAfterApproval : Except Error Error := do
  let (resourceState, awaitPerson, issue) ← beginPerCall .hold202
  let (queued, pending) := PersonServer.step profile (withResourceFetch resourceState 21) {}
    ⟨21, 0, 110, 132⟩ issue
  let (waiting, none) ← agentPersonReply profile interface (config sender) 22 awaitPerson pending
    | throw .invalidInput
  let (_, some (.person poll)) ← agentPoll (config sender) 320 waiting | throw .invalidInput
  let approved := queued.decide 23 132 .approve
  let (_, .failed error) := PersonServer.step profile interface approved {now := 320} poll
    | throw .invalidInput
  return error

set_option maxRecDepth 4096 in
public theorem expired_challenge_gets_token_endpoint_error :
    expiredResourceChallenge = .ok .expiredResourceToken ∧
      expiredChallengeAfterApproval = .ok .expiredResourceToken := by
  exact ⟨rfl, rfl⟩

public def expiredPresentedAtIssue (audience : Name) : Except Error Error := do
  let (_, _, request) ← beginPerCall .hold202
  let .issue original := request.body | throw .invalidInput
  let .auth claims := original.presented.claims | throw .invalidPresentedToken
  let presented := fixtureToken (.auth { claims with
    common := { claims.common with exp := 22 }
    bound := { claims.bound with aud := audience } })
  let issue := {original with presented}
  let request ← signAgentRequest (config sender) 22 agentToken
    { request with body := .issue issue, rawBody := some (issueFields issue) }
  let (_, .failed error) := PersonServer.step profile interface {} {now := 22} request
    | throw .invalidInput
  return error

set_option maxRecDepth 4096 in
public theorem expired_presented_token_requires_other_checks_to_pass :
    expiredPresentedAtIssue resource = .ok .expiredPresentedToken ∧
      expiredPresentedAtIssue 31 = .ok .invalidPresentedToken := by
  exact ⟨rfl, rfl⟩

public def presentedExpiryWhileAwaitingConsent (delivery : Delivery) : Except Error (Error × Error) := do
  let .person claims := (personToken resource).claims | throw .invalidJwt
  let person := fixtureToken (.person { claims with common := { claims.common with exp := 25 } })
  let (resourceState, awaiting, issue) ← beginPerCall delivery interface person
  let (queued, pending) := PersonServer.step profile (withResourceFetch resourceState 21) {}
    ⟨21, 0, 110, 132⟩ issue
  let (waiting, none) ← agentPersonReply profile interface (config sender) 22 awaiting pending
    | throw .invalidInput
  let (awaitReply, some (.person poll)) ← agentPoll (config sender) 24 waiting | throw .invalidInput
  let (queued, .pending _) := PersonServer.step profile interface queued {now := 24} poll
    | throw .invalidInput
  let (waiting, none) ← agentPersonReply profile interface (config sender) 24 awaitReply pending
    | throw .invalidInput
  let (_, some (.person poll)) ← agentPoll (config sender) 26 waiting | throw .invalidInput
  let (retired, .failed reason) := PersonServer.step profile interface queued {now := 26} poll
    | throw .invalidInput
  let (_, .failed again) := PersonServer.step profile interface retired {now := 27} poll
    | throw .invalidInput
  return (reason, again)

set_option maxRecDepth 4096 in
public theorem pending_approval_retires_when_presented_token_expires :
    presentedExpiryWhileAwaitingConsent .hold202 = .ok (.expiredPresentedToken, .gone) ∧
      presentedExpiryWhileAwaitingConsent .retry401 = .ok (.expiredPresentedToken, .gone) := by
  exact ⟨rfl, rfl⟩

end AAuth.Examples
