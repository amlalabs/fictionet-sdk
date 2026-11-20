module

public import AAuth.Scan

@[expose] public section

namespace AAuth

structure Table (α : Type) (capacity : Nat) where
  rows : List α
  bounded : rows.length ≤ capacity

def Table.empty : Table α n := ⟨[], Nat.zero_le n⟩
def Table.find (t : Table α n) (p : α → Bool) : Option α := t.rows.find? p

def Table.add (t : Table α n) (row : α) : Except Error (Table α n) :=
  if room : t.rows.length < n then .ok ⟨row :: t.rows, Nat.succ_le_of_lt room⟩
  else .error .capacity

def Table.keep (t : Table α n) (p : α → Bool) : Table α n :=
  ⟨t.rows.filter p, Nat.le_trans (List.length_filter_le _ _) t.bounded⟩

def Table.change (t : Table α n) (p : α → Bool) (row : α) : Table α n :=
  ⟨t.rows.map (fun old => if p old then row else old), by simpa using t.bounded⟩

structure Revoked where
  token : TokenRef
  untilTime : Nat

inductive WorkState (f : Formats) where
  | waiting
  | expired
  | completed (token : TokenRef) (envelope : f.Jose) (exp : Time) (retainThrough : Time) (result : Name)

structure Job (f : Formats) where
  document : Proposal f
  call : Call f
  delivery : Delivery
  pending : Name
  deadline : Time
  parentExpiry : Time
  base : TokenRef
  identity : Identity
  signingKey : Key
  account : Option Name
  status : WorkState f := .waiting

structure Resource (f : Formats) (p : Profile) where
  jobs : Table (Job f) p.limits.entries := .empty
  revoked : Table Revoked p.limits.entries := .empty
  subjects : Table Subject p.limits.entries := .empty

inductive Withdrawal where
  | agentToken | resourceToken

def Withdrawal.error : Withdrawal → Error
  | .agentToken => .revokedAgentToken
  | .resourceToken => .revokedResourceToken

structure Approval (f : Formats) where
  challenge : ResourceClaims f
  presentedExpiry : Time
  proposal : Proposal f
  owner : Key
  ownerSubject : Name
  ownerToken : TokenRef
  pending : Name
  deadline : Time
  status : Option Decision := none
  withdrawal : Option Withdrawal := none

def Approval.operation (approval : Approval f) : Operation := approval.proposal.call.operation

/-- A signed withdrawal stays with the pending exchange until it is retired,
    even if the token's entry in the revocation table can be discarded. -/
def Approval.withdraw (row : Approval f) (cause : Withdrawal) (token : TokenRef) : Approval f :=
  let dependency := match cause with
    | .agentToken => row.ownerToken
    | .resourceToken => row.challenge.common.ref
  if dependency = token ∧ row.withdrawal.isNone then {row with withdrawal := some cause} else row

structure PersonServer (f : Formats) (p : Profile) where
  approvals : Table (Approval f) p.limits.entries := .empty
  revoked : Table Revoked p.limits.entries := .empty

structure Pending where
  origin : Name
  location : Name
  retryAfter : Nat
  deriving DecidableEq, Repr

inductive Result where
  | executed (value : Name)
  | retained (value : Name)
  deriving DecidableEq, Repr

inductive ResourceReply (f : Formats) where
  | challenge (token : Jwt f) (held : Option Pending)
  | result (reply : Result)
  | document (document : Document f)
  | revoked
  | failed (reason : Error)

structure Audit where
  reference : R3Ref
  time : Time
  person : Name
  subject : Name
  agentJkt : Name
  agent : Name
  deriving DecidableEq, Repr

inductive PersonReply (f : Formats) where
  | issued (token : Jwt f) (expiresIn : Nat) (audit : Option Audit)
  | pending (poll : Pending)
  | revoked
  | failed (reason : Error)

def isLive (now exp : Time) : Bool := decide (now.toNat < exp.toNat)

def Job.retainedAt (now : Time) (job : Job f) : Bool :=
  match job.status with
  | .waiting | .expired => isLive now job.parentExpiry
  | .completed _ _ _ retention _ =>
    isLive now job.parentExpiry || decide (now.toNat ≤ retention.toNat)

def Revoked.retainedAt (now : Time) (row : Revoked) : Bool := decide (now.toNat ≤ row.untilTime)

def Resource.tick (r : Resource f p) (now : Time) : Resource f p :=
  { r with jobs := r.jobs.keep (Job.retainedAt now), revoked := r.revoked.keep (Revoked.retainedAt now) }

def PersonServer.tick (ps : PersonServer f p) (now : Time) : PersonServer f p :=
  { approvals := ps.approvals.keep fun approval => isLive now approval.deadline
    revoked := ps.revoked.keep (Revoked.retainedAt now) }

def isRevoked (rows : Table Revoked n) (now : Time) (token : TokenRef) : Bool :=
  (rows.find fun row => row.token == token && decide (now.toNat ≤ row.untilTime)).isSome

def checkRevoked (r : Resource f p) (now : Time) (token : TokenRef) : Except Error Unit :=
  if isRevoked r.revoked now token then .error .revokedJwt else .ok ()

def recordRevocationScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (rows : Table Revoked p.limits.entries)
    (now : Time) (req : Request f) (notice : Revocation) (target : Target)
    (issuer : Name) (metadata : Metadata) : m (Table Revoked p.limits.entries) := do
  if req.method ≠ .post ∨ req.target ≠ target ∨ req.rawBody.isNone then
    throw .invalidInput
  Scan.visits fun _ => httpRequestVisitBound p.limits.components
  let caller ← fromExcept (checkServer p api now req metadata .mandatory)
  if caller ≠ issuer then throw .unsupportedIssuer
  let token : TokenRef := ⟨caller, notice.jti⟩
  let matchToken := fun row : Revoked => row.token == token
  let bound := notice.exp.toNat + p.revokeSkew
  Scan.visits fun _ => rows.rows.length
  if (rows.find matchToken).isSome then return rows
  Scan.visits fun _ => rows.rows.length
  fromExcept (rows.add ⟨token, bound⟩)

def recordRevocation (p : Profile) (api : Interface f) (rows : Table Revoked p.limits.entries)
    (now : Time) (req : Request f) (notice : Revocation) (target : Target)
    (issuer : Name) (metadata : Metadata) : Except Error (Table Revoked p.limits.entries) :=
  recordRevocationScanning p api rows now req notice target issuer metadata

def receiveRevocationScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (notice : Revocation) : m (Resource f p) := do
  let revoked ← recordRevocationScanning p api r.revoked s.now req notice p.revokeEndpoint
    p.personServer .person
  return { r with revoked }

def receiveRevocation (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (notice : Revocation) : Except Error (Resource f p) :=
  receiveRevocationScanning p api r s req notice

def makeChallenge (p : Profile) (api : Interface f) (s : Stamp) (presented : Presented f)
    (r3 : Option R3Ref) (scope : Option f.Scope) (account : Option Name) : Jwt f :=
  let b := presented.bound
  let claims : ResourceClaims f :=
    { common := stamped s .resource .resource p.resource (expiresAt s.now 300)
      aud := b.identity.ps
      identity := b.identity
      presentedJti := presented.common.jti
      agentJkt := api.thumbprint b.key
      scope
      account
      loginHint := none
      r3 }
  ⟨.resource claims, api.signedResource claims⟩

def validateResourceCredentialScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p)
    (now : Time) (req : Request f) (token : Jwt f) : m (Presented f) := do
  let key ← match token.claims with
    | .person c => pure c.bound.key
    | .auth c => pure c.bound.key
    | _ => throw .personTokenRequired
  let presented ← fromExcept (validatePresented api now p.resource key token)
  if presented.bound.identity.ps ≠ p.personServer then throw .unsupportedIssuer
  Scan.visits fun _ => r.revoked.rows.length
  fromExcept (checkRevoked r now presented.common.ref)
  Scan.visits fun _ => httpRequestVisitBound p.limits.components
  fromExcept (validateHttp p api now req key p.additional .optional)
  return presented

def validateResourceCredential (p : Profile) (api : Interface f) (r : Resource f p)
    (now : Time) (req : Request f) (token : Jwt f) : Except Error (Presented f) :=
  validateResourceCredentialScanning p api r now req token

def rememberSubjectScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (r : Resource f p) (identity : Identity) : m (Resource f p) := do
  let subject := identity.subject
  Scan.visits fun _ => r.subjects.rows.length
  if (r.subjects.find (· == subject)).isSome then return r
  Scan.visits fun _ => r.subjects.rows.length
  let subjects ← fromExcept (r.subjects.add subject)
  return {r with subjects}

def rememberSubject (r : Resource f p) (identity : Identity) : Except Error (Resource f p) :=
  rememberSubjectScanning r identity

def acceptScope (api : Interface f) (scope : Option f.Scope) (op : Operation) : Bool :=
  match scope with
  | none => true
  | some value => (api.scopeOK value op).decide

def checkDocument (api : Interface f) (reference : R3Ref)
    (document : Document f) : Except Error Unit := do
  if document.reference ≠ reference ∨ !(api.documentOK document).decide then throw .invalidDocument
  return ()

def addProposalScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (call : Call f) (delivery : Delivery) :
    m (Resource f p × ResourceReply f) := do
  let some document := api.createProposal call | throw .invalidDocument
  fromExcept (checkDocument api document.reference document)
  let .proposal stored := document.description | throw .invalidDocument
  if call.operation ≠ stored.operation ∨ !(api.parametersOK call stored).decide then
    throw .invalidDocument
  if (p.classReference.map (fun ref =>
      ref.digest == document.reference.digest || ref.uri == document.reference.uri)).getD false then
    throw .invalidDocument
  Scan.visits fun _ => r.jobs.rows.length
  if (r.jobs.find fun job => job.document.reference.digest == document.reference.digest ||
      job.document.reference.uri == document.reference.uri ||
      (delivery == .hold202 && job.delivery == .hold202 && job.pending == s.pending)).isSome then
    throw .capacity
  let deadline := min a.common.exp (expiresAt s.now p.limits.pendingTTL)
  let proposal := ⟨document.reference, document.bytes, stored⟩
  let job : Job f := ⟨proposal, call, delivery, s.pending, deadline, a.common.exp, a.common.ref,
    a.bound.identity, a.bound.key, a.account, .waiting⟩
  Scan.visits fun _ => r.jobs.rows.length
  let jobs ← fromExcept (r.jobs.add job)
  let pending := match delivery with
    | .retry401 => none
    | .hold202 => some (⟨p.resource, s.pending, p.limits.retryAfter⟩ : Pending)
  return ({r with jobs}, .challenge
    (makeChallenge p api s (.auth a) (some document.reference) a.scope a.account) pending)

def addProposal (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (call : Call f) (delivery : Delivery) :
    Except Error (Resource f p × ResourceReply f) :=
  addProposalScanning p api r s a call delivery

def checkCompletion (api : Interface f) (a : AuthClaims f) (g : Grant) (job : Job f)
    (retry : Option (Call f)) : Except Error Unit :=
  if g.reference ≠ job.document.reference ∨ a.bound.identity ≠ job.identity ∨
      a.bound.key ≠ job.signingKey ∨ a.account ≠ job.account ∨
      job.parentExpiry.toNat < a.common.exp.toNat then .error .invalidDocument
  else if ¬ approvedOperation g job.call.operation ∨
      !acceptScope api a.scope job.call.operation then .error .missingGrant
  else match retry with
    | none => .ok ()
    | some actual =>
      if actual.operation ≠ job.document.call.operation ∨
          !(api.parametersOK actual job.document.call).decide then
        .error .badParameters
      else .ok ()

def usedGrant (rows : Table (Job f) n) (key : TokenRef) : Bool :=
  (rows.find fun row =>
    match row.status with
    | .waiting | .expired => false
    | .completed token _ _ _ _ => token == key).isSome

def consumeScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f)) :
    m (Resource f p × ResourceReply f) := do
  let key := a.common.ref
  match job.status with
  | .waiting =>
    if !isLive s.now job.deadline then
      Scan.visits fun _ => r.jobs.rows.length
      let jobs := r.jobs.change (fun row => row.document.reference == job.document.reference)
        {job with status := .expired}
      return ({r with jobs}, .failed .pendingExpired)
    else
      Scan.visits fun _ => r.jobs.rows.length
      if usedGrant r.jobs key then throw .gone
      let result := api.execute (retry.getD job.call)
      let configured := expiresAt s.now p.limits.resultTTL
      let hold := match job.delivery with
        | .retry401 => configured
        | .hold202 => max a.common.exp configured
      let completed := { job with status := .completed key envelope a.common.exp hold result }
      Scan.visits fun _ => r.jobs.rows.length
      let jobs := r.jobs.change (fun row => row.document.reference == job.document.reference) completed
      return ({r with jobs}, .result (.executed result))
  | .expired => throw .gone
  | .completed used original _ retention result =>
    letI := api.joseEq
    if key ≠ used ∨ envelope ≠ original ∨
        retention.toNat < s.now.toNat then
      throw .gone
    else return (r, .result (.retained result))

def consume (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f)) :
    Except Error (Resource f p × ResourceReply f) :=
  consumeScanning p api r s a envelope job retry

def completeScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f) (retry : Option (Call f)) :
    m (Resource f p × ResourceReply f) := do
  Scan.visits fun _ => g.granted.operations.length
  fromExcept (checkCompletion api a g job retry)
  Scan.visits fun _ => r.revoked.rows.length
  fromExcept (checkRevoked r s.now job.base)
  consumeScanning p api r s a envelope job retry

def complete (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f) (retry : Option (Call f)) :
    Except Error (Resource f p × ResourceReply f) :=
  completeScanning p api r s a envelope g job retry

def checkRequestedOperationsScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ops : OperationSet) : m Unit := do
  Scan.visits fun _ => p.limits.operations + 1
  if ¬ setBound p ops then throw .capacity
  let some reference := p.classReference | throw .invalidDocument
  let some doc := api.loadDocument reference | throw .invalidDocument
  fromExcept (checkDocument api reference doc)
  let .class source := doc.description | throw .invalidDocument
  Scan.visits fun _ => p.limits.operations + 1
  if ¬ setBound p source then throw .capacity
  Scan.visits fun _ => 2 * narrowingVisitBound p.limits.operations
  if !narrows ops source || !narrows source ops then throw .missingGrant

def authorizeResourceScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (requested : Option OperationSet) (scope : Option f.Scope)
    (account : Option Name) : m (Resource f p × ResourceReply f) := do
  if req.method ≠ .post ∨ req.target ≠ p.authorizationEndpoint then throw .invalidInput
  let token ← fromExcept (jwtKey req)
  let .person person ← validateResourceCredentialScanning p api r s.now req token
    | throw .personTokenRequired
  if let some ops := requested then
    checkRequestedOperationsScanning p api ops
  if scope.isNone ∧ p.classReference.isNone then throw .invalidInput
  let r ← rememberSubjectScanning r person.bound.identity
  return (r, .challenge (makeChallenge p api s (.person person) p.classReference scope account) none)

def authorizeResource (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (requested : Option OperationSet) (scope : Option f.Scope)
    (account : Option Name) : Except Error (Resource f p × ResourceReply f) :=
  authorizeResourceScanning p api r s req requested scope account

def resourceActionScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) : m (Resource f p × ResourceReply f) := do
  if req.target.authority ≠ p.resource then throw .invalidInput
  match req.body with
  | .revoke notice =>
    let updated ← receiveRevocationScanning p api r s req notice
    return (updated, .revoked)
  | .fetch uri =>
    if req.method ≠ .get ∨ req.target.path ≠ uri ∨ req.rawBody.isSome then throw .invalidInput
    Scan.visits fun _ => httpRequestVisitBound p.limits.components
    let issuer ← fromExcept (checkServer p api s.now req .person .optional)
    if issuer ≠ p.personServer then throw .unsupportedIssuer
    Scan.visits fun _ => r.jobs.rows.length
    if let some job := r.jobs.find (fun row => row.document.reference.uri == uri) then
      return (r, .document job.document.toDocument)
    let some reference := p.classReference | throw .gone
    if reference.uri ≠ uri then throw .gone
    let some doc := api.loadDocument reference | throw .gone
    fromExcept (checkDocument api reference doc)
    return (r, .document doc)
  | .authorize scope account =>
    authorizeResourceScanning p api r s req none scope account
  | .authorizeOperations ops scope account =>
    authorizeResourceScanning p api r s req (some ops) scope account
  | .invoke call =>
    let token ← fromExcept (jwtKey req)
    let presented ← validateResourceCredentialScanning p api r s.now req token
    let .auth a := presented | do
      let some reference := p.classReference | throw .missingGrant
      let r ← rememberSubjectScanning r presented.bound.identity
      return (r, .challenge (makeChallenge p api s presented (some reference) none none) none)
    let r ← rememberSubjectScanning r a.bound.identity
    if !acceptScope api a.scope call.operation then throw .missingGrant
    match a.grant with
    | none =>
      if a.scope.isNone ∨ p.classReference.isSome then throw .missingGrant
      return (r, .result (.executed (api.execute call)))
    | some g =>
      Scan.visits fun _ => 2 * (p.limits.operations + 1)
      if ¬ grantBound p g then throw .capacity
      if p.classReference = some g.reference then
        Scan.visits fun _ => p.limits.operations
        if approvedOperation g call.operation then return (r, .result (.executed (api.execute call)))
        Scan.visits fun _ => p.limits.operations
        if ¬ perCallOperation g call.operation then throw .missingGrant
        addProposalScanning p api r s a call (api.chooseDelivery call)
      else
        Scan.visits fun _ => r.jobs.rows.length
        let some job := r.jobs.find fun row => row.document.reference.digest == g.reference.digest
          | throw .gone
        if job.delivery ≠ .retry401 then throw .gone
        completeScanning p api r s a token.jose g job (some call)
  | .resourcePoll pending =>
    if req.method ≠ .get ∨ req.rawBody.isSome ∨ req.target.path ≠ pending then throw .invalidInput
    let token ← fromExcept (jwtKey req)
    let .auth a ← validateResourceCredentialScanning p api r s.now req token | throw .missingGrant
    let r ← rememberSubjectScanning r a.bound.identity
    let some g := a.grant | throw .missingGrant
    Scan.visits fun _ => 2 * (p.limits.operations + 1)
    if ¬ grantBound p g then throw .capacity
    Scan.visits fun _ => r.jobs.rows.length
    let some job := r.jobs.find fun row => row.delivery == .hold202 && row.pending == pending
      | throw .gone
    completeScanning p api r s a token.jose g job none
  | _ => throw .invalidInput

def resourceAction (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) : Except Error (Resource f p × ResourceReply f) :=
  resourceActionScanning p api r s req

def Resource.step (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (request : Request f) : Resource f p × ResourceReply f :=
  let live := r.tick s.now
  match resourceAction p api live s request with
  | .ok reply => reply
  | .error error => (live, .failed error)

/-- The PS signs a bodyless GET for the reference on the configured resource. -/
def documentFetchRequest (p : Profile) (now : Time)
    (sign : Time → Request f → Option (SignatureInput f)) (reference : R3Ref) : Request f :=
  let request : Request f :=
    ⟨.get, ⟨p.resource, reference.uri⟩, none, none, none, .fetch reference.uri⟩
  { request with signature := sign now request }

/-- A synchronous, typed document transport. The PS supplies a signer and the
    document reaches it only through the checked resource fetch endpoint. -/
def Interface.withResourceFetch (api : Interface f) (p : Profile) (r : Resource f p)
    (now : Time) (sign : Time → Request f → Option (SignatureInput f)) : Interface f :=
  { api with loadDocument := fun reference =>
      match (r.step p api ⟨now, 0, 0, 0⟩ (documentFetchRequest p now sign reference)).2 with
      | .document document => some document
      | _ => none }

def checkAgentCredential (p : Profile) (api : Interface f) (now : Time)
    (req : Request f) (bodyCoverage : BodyCoverage) : Except Error AgentClaims := do
  let token ← jwtKey req
  let .agent a := token.claims | throw .invalidJwt
  validateJwt api now .agent .agent token
  if a.common.iss ≠ p.agentProvider then throw .unsupportedIssuer
  -- §5.2: `sub` is an agent identifier `aauth:local@domain` in the AP's domain.
  if !(api.agentOK a.common.iss a.sub).decide then throw .invalidJwt
  if let some person := a.ps then
    if !(api.issuerOK person).decide then throw .invalidJwt
  validateHttp p api now req a.key [] bodyCoverage
  return a

def validatePersonServerAgentScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (bodyCoverage : BodyCoverage) : m AgentClaims := do
  Scan.visits fun _ => httpRequestVisitBound p.limits.components
  let agent ← fromExcept (checkAgentCredential p api now req bodyCoverage)
  Scan.visits fun _ => ps.revoked.rows.length
  if isRevoked ps.revoked now agent.common.ref then throw .revokedJwt
  return agent

def validatePersonServerAgent (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (bodyCoverage : BodyCoverage) : Except Error AgentClaims :=
  validatePersonServerAgentScanning p api ps now req bodyCoverage

def receivePersonServerRevocationScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (notice : Revocation) : m (PersonServer f p) := do
  let some endpoint := p.personRevokeEndpoint | throw .invalidInput
  let some input := req.signature | throw .invalidSignature
  let .server _ metadata _ := input.key | throw .unsupportedScheme
  let (issuer, cause) ← match metadata with
    | .agent => pure (p.agentProvider, Withdrawal.agentToken)
    | .resource => pure (p.resource, Withdrawal.resourceToken)
    | _ => throw .unsupportedIssuer
  let revoked ← recordRevocationScanning p api ps.revoked now req notice endpoint issuer metadata
  Scan.visits fun _ => ps.approvals.rows.length
  let approvals : Table (Approval f) p.limits.entries :=
    ⟨ps.approvals.rows.map (fun row => row.withdraw cause ⟨issuer, notice.jti⟩),
      by simpa using ps.approvals.bounded⟩
  return { approvals, revoked }

def receivePersonServerRevocation (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (notice : Revocation) : Except Error (PersonServer f p) :=
  receivePersonServerRevocationScanning p api ps now req notice

def presentedForIssue (p : Profile) (api : Interface f) (now : Time) (agent : AgentClaims)
    (envelope : Issue f) : Except Error (ResourceClaims f × Presented f) := do
  let .resource c := envelope.challenge.claims | throw .invalidResourceToken
  match validateJwt api now .resource .resource envelope.challenge with
  | .error .expiredJwt => throw .expiredResourceToken
  | .error _ => throw .invalidResourceToken
  | .ok () => pure ()
  if c.aud ≠ p.personServer ∨ c.identity.ps ≠ p.personServer ∨
      c.common.iss ≠ p.resource ∨ c.agentJkt ≠ api.thumbprint agent.key then
    throw .invalidResourceToken
  let presented ← match validatePresented api now c.common.iss agent.key envelope.presented with
    | .ok result => pure result
    | .error .expiredJwt => throw .expiredPresentedToken
    | .error _ => throw .invalidPresentedToken
  if c.presentedJti ≠ presented.common.jti ∨ c.identity ≠ presented.bound.identity then
    throw .invalidResourceToken
  if c.scope.isNone ∧ c.r3.isNone then throw .invalidResourceToken
  return (c, presented)

def makeGrantScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (reference : R3Ref) (d : Document f) : m Grant := do
  fromExcept (checkDocument api reference d)
  match d.description with
  | .class source =>
    Scan.visits fun _ => p.limits.operations + 1
    if ¬ setBound p source then throw .capacity
    let g := {api.classGrant source with reference}
    Scan.visits fun _ => 2 * (p.limits.operations + 1)
    if ¬ grantBound p g then throw .capacity
    Scan.visits fun _ => 2 * narrowingVisitBound p.limits.operations
    if !narrows g.granted source ||
        !(g.perCall.map (fun ops => narrows ops source)).getD true then throw .missingGrant
    return g
  | .proposal call =>
    let g : Grant := ⟨reference, ⟨call.operation.vocabulary, [call.operation.id]⟩, none⟩
    Scan.visits fun _ => 1
    if ¬ grantBound p g then throw .capacity
    return g
  | .release .. => throw .invalidDocument

def makeGrant (p : Profile) (api : Interface f) (reference : R3Ref)
    (d : Document f) : Except Error Grant :=
  makeGrantScanning p api reference d

def grantExpiry (s : Stamp) (agent : AgentClaims) (presentedExpiry : Time) : Time :=
  min (expiresAt s.now 3600) (min agent.common.exp presentedExpiry)

def issueAuth (p : Profile) (api : Interface f) (s : Stamp) (agent : AgentClaims)
    (c : ResourceClaims f) (presentedExpiry : Time) (grant : Option Grant) :
    Except Error (PersonReply f) := do
  let exp := grantExpiry s agent presentedExpiry
  if !isLive s.now exp then throw .expiredPresentedToken
  let claims : AuthClaims f :=
    { common := stamped s .auth .person p.personServer exp
      bound := ⟨c.common.iss, agent.key, c.identity⟩
      scope := c.scope
      account := c.account
      grant }
  let audit := c.r3.map fun r =>
    (⟨r, s.now, c.identity.ps, c.identity.sub, c.agentJkt, agent.sub⟩ : Audit)
  return .issued ⟨.auth claims, api.signedAuth claims⟩ (exp.toNat - s.now.toNat) audit

def pollApprovalScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) : m (PersonServer f p × PersonReply f) := do
  if req.method ≠ .get ∨ req.rawBody.isSome ∨ req.target.path ≠ pending then throw .invalidInput
  let agent ← validatePersonServerAgentScanning p api ps s.now req .optional
  Scan.visits fun _ => ps.approvals.rows.length
  let some approval := ps.approvals.find (fun row => row.pending == pending) | throw .gone
  if approval.owner ≠ agent.key ∨ approval.ownerSubject ≠ agent.sub then throw .wrongKey
  Scan.visits fun _ => ps.approvals.rows.length
  let remaining := {ps with approvals := ps.approvals.keep fun row => row.pending != pending}
  if let some withdrawal := approval.withdrawal then
    return (remaining, .failed withdrawal.error)
  Scan.visits fun _ => ps.revoked.rows.length
  if isRevoked ps.revoked s.now approval.challenge.common.ref then
    return (remaining, .failed .revokedResourceToken)
  if !isLive s.now approval.presentedExpiry then
    return (remaining, .failed .expiredPresentedToken)
  let some decision := approval.status |
    return (ps, .pending ⟨p.personServer, pending, p.limits.retryAfter⟩)
  match decision with
  | .deny => return (remaining, .failed .denied)
  | .approve =>
    let challenge := approval.challenge
    if !isLive s.now challenge.common.exp then
      return (remaining, .failed .expiredResourceToken)
    let some reference := challenge.r3 | throw .invalidResourceToken
    let op := approval.operation
    let grant : Grant := ⟨reference, ⟨op.vocabulary, [op.id]⟩, none⟩
    return (remaining, ← fromExcept
      (issueAuth p api s agent challenge approval.presentedExpiry (some grant)))

def pollApproval (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) : Except Error (PersonServer f p × PersonReply f) :=
  pollApprovalScanning p api ps s req pending

def issueContextScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    m (AgentClaims × ResourceClaims f × Presented f) := do
  if req.method ≠ .post ∨ req.target ≠ p.authEndpoint ∨ req.rawBody.isNone then
    throw .invalidInput
  let agent ← validatePersonServerAgentScanning p api ps s.now req .mandatory
  let (c, presented) ← fromExcept (presentedForIssue p api s.now agent issue)
  Scan.visits fun _ => ps.revoked.rows.length
  if isRevoked ps.revoked s.now c.common.ref then throw .revokedResourceToken
  if c.loginHint ≠ issue.loginHint then throw .invalidResourceToken
  if let some scope := c.scope then
    if api.authorizeScope issue scope = .deny then throw .denied
  return (agent, c, presented)

def issueContext (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    Except Error (AgentClaims × ResourceClaims f × Presented f) :=
  issueContextScanning p api ps s req issue

def personIssueScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) : m (PersonServer f p × PersonReply f) := do
  let (agent, c, presented) ← issueContextScanning p api ps s req issue
  let originalExpiry := presented.common.exp
  let some reference := c.r3 | return (ps, ← fromExcept (issueAuth p api s agent c originalExpiry none))
  let some doc := api.loadDocument reference | throw .invalidDocument
  let grant ← makeGrantScanning p api reference doc
  match doc.description with
  | .class _ =>
    if api.consent issue doc = .deny then throw .denied
    return (ps, ← fromExcept (issueAuth p api s agent c originalExpiry (some grant)))
  | .proposal proposed =>
    if api.consent issue doc = .deny then throw .denied
    let .auth auth := presented | throw .invalidPresentedToken
    let some original := auth.grant | throw .invalidPresentedToken
    Scan.visits fun _ => 2 * (p.limits.operations + 1) + p.limits.operations
    if ¬ grantBound p original ∨ ¬ perCallOperation original proposed.operation ∨
        !acceptScope api auth.scope proposed.operation then throw .invalidPresentedToken
    Scan.visits fun _ => ps.approvals.rows.length
    if (ps.approvals.find (fun row => row.pending == s.pending)).isSome then throw .capacity
    let deadline := expiresAt s.now p.limits.pendingTTL
    Scan.visits fun _ => ps.approvals.rows.length
    let approvals ← fromExcept (ps.approvals.add
      { challenge := c, presentedExpiry := originalExpiry
        proposal := ⟨doc.reference, doc.bytes, proposed⟩
        owner := agent.key, ownerSubject := agent.sub, ownerToken := agent.common.ref
        pending := s.pending, deadline })
    return ({ps with approvals}, .pending ⟨p.personServer, s.pending, p.limits.retryAfter⟩)
  | .release .. => throw .invalidDocument

def personIssue (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) : Except Error (PersonServer f p × PersonReply f) :=
  personIssueScanning p api ps s req issue

def personActionScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) : m (PersonServer f p × PersonReply f) := do
  if req.target.authority ≠ p.personServer then throw .invalidInput
  match req.body with
  | .revoke notice =>
    let updated ← receivePersonServerRevocationScanning p api ps s.now req notice
    return (updated, .revoked)
  | .issue issue => personIssueScanning p api ps s req issue
  | .personPoll pending => pollApprovalScanning p api ps s req pending
  | _ => throw .invalidInput

def personAction (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) : Except Error (PersonServer f p × PersonReply f) :=
  personActionScanning p api ps s req

def PersonServer.step (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (request : Request f) : PersonServer f p × PersonReply f :=
  let live := ps.tick s.now
  match personAction p api live s request with
  | .ok reply => reply
  | .error error => (live, .failed error)

/-- Trusted local consent action, keyed to the PS pending record. First decision wins. -/
def PersonServer.decide (ps : PersonServer f p) (now : Time) (pending : Name)
    (decision : Decision) : PersonServer f p :=
  let live := ps.tick now
  match live.approvals.find (fun row => row.pending == pending) with
  | some a =>
    if a.status.isSome then live
    else {live with approvals :=
      live.approvals.change (fun row => row.pending == pending) {a with status := some decision}}
  | none => live

/-- The ordinary transition is the interpretation with erased scan charges. -/
theorem credential_unmetered (p : Profile) (api : Interface f) (r : Resource f p)
    (now : Time) (req : Request f) (token : Jwt f) :
    validateResourceCredentialScanning p api r now req token =
      validateResourceCredential p api r now req token := rfl

theorem subject_unmetered (r : Resource f p) (identity : Identity) :
    rememberSubjectScanning r identity = rememberSubject r identity := rfl

theorem consume_unmetered (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (job : Job f) (retry : Option (Call f)) :
    consumeScanning p api r s a envelope job retry = consume p api r s a envelope job retry := rfl

theorem complete_unmetered (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (envelope : f.Jose) (g : Grant) (job : Job f) (retry : Option (Call f)) :
    completeScanning p api r s a envelope g job retry = complete p api r s a envelope g job retry := rfl

theorem agent_credential_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (bodyCoverage : BodyCoverage) :
    validatePersonServerAgentScanning p api ps now req bodyCoverage =
      validatePersonServerAgent p api ps now req bodyCoverage := rfl

theorem revocation_unmetered (p : Profile) (api : Interface f) (rows : Table Revoked p.limits.entries)
    (now : Time) (req : Request f) (notice : Revocation) (target : Target)
    (issuer : Name) (metadata : Metadata) :
    recordRevocationScanning p api rows now req notice target issuer metadata =
      recordRevocation p api rows now req notice target issuer metadata := rfl

theorem person_revocation_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (notice : Revocation) :
    receivePersonServerRevocationScanning p api ps now req notice =
      receivePersonServerRevocation p api ps now req notice := rfl

theorem grant_unmetered (p : Profile) (api : Interface f) (reference : R3Ref) (d : Document f) :
    makeGrantScanning p api reference d = makeGrant p api reference d := rfl

theorem context_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    issueContextScanning p api ps s req issue = issueContext p api ps s req issue := rfl

theorem issue_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    personIssueScanning p api ps s req issue = personIssue p api ps s req issue := rfl

theorem poll_unmetered (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) :
    pollApprovalScanning p api ps s req pending = pollApproval p api ps s req pending := rfl

end AAuth
