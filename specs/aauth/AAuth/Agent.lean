import AAuth.Machines

namespace AAuth

/-- The signing adapter signs the supplied request and supplies its signature input.
    The issue encoder provides the physical bytes used in the HTTP content digest. -/
structure AgentConfig (f : Formats) where
  key : Key
  credential : Jwt f
  sign : Time → Jwt f → Request f → Option (SignatureInput f)
  encodeIssue : Issue f → f.Bytes

inductive AgentOperation (f : Formats) where
  | authorize (scope : Option f.Scope) (account : Option Name)
  | authorizeOperations (operations : OperationSet) (scope : Option f.Scope) (account : Option Name)
  | invoke (call : Call f) (delivery : Delivery)

/-- Transport routes requests by role and delivers responses from that role's endpoint. -/
inductive AgentOutbound (f : Formats) where
  | resource (request : Request f)
  | person (request : Request f)

/-- One in-flight exchange, including any held resource request or Person Server poll. -/
structure AgentExchange (f : Formats) where
  original : Request f
  presented : Jwt f
  operation : AgentOperation f

structure AgentChallenge (f : Formats) where
  exchange : AgentExchange f
  challenge : ResourceClaims f
  held : Option (Pending × Nat)
  personLocation : Option Name := none

inductive AgentState (f : Formats) where
  | idle
  | awaitResource (exchange : AgentExchange f)
  | awaitPerson (challenge : AgentChallenge f)
  | waitPerson (challenge : AgentChallenge f) (pending : Pending) (notBefore : Nat)
  | waitResource (pending : Pending) (auth : Jwt f) (notBefore : Nat)
  | awaitCompletion
  | authorized (token : Jwt f)
  | complete (result : Result)

def signAgentRequest (cfg : AgentConfig f) (now : Time) (token : Jwt f) (req : Request f) :
    Except Error (Request f) := do
  let some signature := cfg.sign now token req | throw .invalidSignature
  return { req with signature := some { signature with key := .jwt token } }

def agentStart (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (state : AgentState f) (target : Target) (presented : Jwt f) (operation : AgentOperation f)
    (query : Option Name := none) (rawBody : Option f.Bytes := none) :
    Except Error (AgentState f × AgentOutbound f) := do
  match state with
  | .idle | .authorized _ | .complete _ => pure ()
  | _ => throw .invalidInput
  if target.authority ≠ p.resource then throw .wrongAudience
  let prior ← validatePresented api now p.resource cfg.key presented
  if prior.bound.identity.ps ≠ p.personServer then throw .unsupportedIssuer
  if let .auth c := prior then
    if let some grant := c.grant then
      if ¬ grantBound p grant then throw .capacity
  if let .authorizeOperations ops .. := operation then
    if ¬ setBound p ops then throw .capacity
  let body := match operation with
    | .authorize scope account => Body.authorize scope account
    | .authorizeOperations operations scope account => Body.authorizeOperations operations scope account
    | .invoke call delivery => Body.invoke call delivery
  let original : Request f := ⟨.post, target, query, rawBody, none, body⟩
  let req ← signAgentRequest cfg now presented original
  return (.awaitResource ⟨original, presented, operation⟩, .resource req)

/-- Protocol §6.7.3. Verify the challenge against the original authenticated request. -/
def verifyResourceChallenge (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (presented token : Jwt f) : Except Error (ResourceClaims f) := do
  let prior ← validatePresented api now p.resource cfg.key presented
  let .resource c := token.claims | throw .invalidResourceToken
  validateJwt api now .resource .resource token
  if c.common.iss ≠ p.resource ∨ c.aud ≠ p.personServer ∨
      c.agentJkt ≠ api.thumbprint cfg.key ∨ c.identity.ps ≠ p.personServer ∨
      c.identity ≠ prior.bound.identity ∨ c.presentedJti ≠ prior.common.jti then
    throw .invalidResourceToken
  return c

/-- Protocol §9.4.4 and the R3 reference binding for a returned grant. -/
def verifyAuthResponse (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (attempt : AgentChallenge f) (token : Jwt f) : Except Error Unit := do
  let .auth auth := token.claims | throw .invalidJwt
  validateJwt api now .auth .person token
  validateBinding api p.resource cfg.key auth.bound
  let c := attempt.challenge
  if auth.common.iss ≠ c.aud ∨ auth.bound.identity ≠ c.identity ∨
      auth.account ≠ c.account then throw .invalidJwt
  if (auth.grant.map Grant.reference) ≠ c.r3 then throw .invalidDocument
  if let some grant := auth.grant then
    if ¬ grantBound p grant then throw .invalidInput
  if let .invoke call _ := attempt.exchange.operation then
    let some grant := auth.grant | throw .missingGrant
    match attempt.exchange.presented.claims with
    | .person _ =>
      if ¬ approvedOperation grant call.operation ∧ ¬ perCallOperation grant call.operation then
        throw .missingGrant
    | _ => if ¬ approvedOperation grant call.operation then throw .missingGrant
    if auth.common.exp.toNat > attempt.exchange.presented.claims.common.exp.toNat then
      throw .invalidJwt
  return ()

def agentResourceReply (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (state : AgentState f) (reply : ResourceReply f) :
    Except Error (AgentState f × Option (AgentOutbound f)) := do
  match state, reply with
  | .awaitResource exchange, .challenge token held =>
    let challenge ← verifyResourceChallenge p api cfg now exchange.presented token
    match exchange.operation, held with
    | .invoke _ .hold202, some pending =>
      if pending.origin ≠ exchange.original.target.authority then throw .wrongAudience
    | .invoke _ .retry401, none | .authorize .., none | .authorizeOperations .., none => pure ()
    | .invoke _ .hold202, none =>
      let .person _ := exchange.presented.claims | throw .invalidInput
      pure ()
    | _, _ => throw .invalidInput
    let issue : Issue f :=
      { challenge := token, presented := exchange.presented, loginHint := challenge.loginHint }
    let request : Request f := ⟨.post, p.authEndpoint, none, some (cfg.encodeIssue issue), none, .issue issue⟩
    let req ← signAgentRequest cfg now cfg.credential request
    let held := held.map fun pending => (pending, now.toNat + pending.retryAfter)
    return (.awaitPerson ⟨exchange, challenge, held, none⟩, some (.person req))
  | .awaitResource _, .result result | .awaitCompletion, .result result =>
    return (.complete result, none)
  | .awaitResource _, .failed error | .awaitCompletion, .failed error => throw error
  | _, _ => throw .invalidInput

def agentPersonReply (p : Profile) (api : Interface f) (cfg : AgentConfig f) (now : Time)
    (state : AgentState f) (reply : PersonReply f) :
    Except Error (AgentState f × Option (AgentOutbound f)) := do
  let .awaitPerson attempt := state | throw .invalidInput
  match reply with
  | .issued token _ _ =>
    verifyAuthResponse p api cfg now attempt token
    if let some (pending, notBefore) := attempt.held then
      return (.waitResource pending token notBefore, none)
    match attempt.exchange.operation with
    | .authorize .. | .authorizeOperations .. => return (.authorized token, none)
    | .invoke .. =>
      let req ← signAgentRequest cfg now token attempt.exchange.original
      match attempt.exchange.presented.claims with
      | .person _ =>
        return (.awaitResource {attempt.exchange with presented := token}, some (.resource req))
      | _ => return (.awaitCompletion, some (.resource req))
  | .pending pending =>
    if pending.origin ≠ p.authEndpoint.authority then throw .wrongAudience
    if let some prior := attempt.personLocation then
      if pending.location ≠ prior then throw .invalidInput
    let attempt := { attempt with personLocation := some pending.location }
    return (.waitPerson attempt pending (now.toNat + pending.retryAfter), none)
  | .failed error => throw error
  | .revoked => throw .invalidInput

def agentPoll (cfg : AgentConfig f) (now : Time) (state : AgentState f) :
    Except Error (AgentState f × Option (AgentOutbound f)) := do
  match state with
  | .waitPerson attempt pending notBefore =>
    if now.toNat < notBefore then return (state, none)
    let request : Request f := ⟨.get, ⟨pending.origin, pending.location⟩, none, none, none,
      .personPoll pending.location⟩
    let req ← signAgentRequest cfg now cfg.credential request
    return (.awaitPerson attempt, some (.person req))
  | .waitResource pending token notBefore =>
    if now.toNat < notBefore then return (state, none)
    if token.claims.common.exp.toNat ≤ now.toNat then throw .expiredJwt
    let request : Request f := ⟨.get, ⟨pending.origin, pending.location⟩, none, none, none,
      .resourcePoll pending.location⟩
    let req ← signAgentRequest cfg now token request
    return (.awaitCompletion, some (.resource req))
  | _ => throw .invalidInput

end AAuth
