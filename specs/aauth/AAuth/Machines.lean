module

public import AAuth.Model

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

inductive WorkState where
  | waiting
  | expired
  | completed (token : TokenRef) (exp : Time) (retainThrough : Time) (result : Name)
  deriving Repr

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
  status : WorkState := .waiting

structure Resource (f : Formats) (p : Profile) where
  jobs : Table (Job f) p.limits.entries := .empty
  revoked : Table Revoked p.limits.entries := .empty
  subjects : Table Subject p.limits.entries := .empty

structure Approval (f : Formats) where
  challenge : ResourceClaims f
  presentedExpiry : Time
  proposal : Proposal f
  owner : Key
  ownerSubject : Name
  pending : Name
  deadline : Time
  status : Option Decision := none

def Approval.operation (approval : Approval f) : Operation := approval.proposal.call.operation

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
  | .completed _ _ retention _ =>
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

def recordRevocation (p : Profile) (api : Interface f) (rows : Table Revoked p.limits.entries)
    (now : Time) (req : Request f) (notice : Revocation) (target : Target)
    (issuer : Name) (metadata : Metadata) : Except Error (Table Revoked p.limits.entries) := do
  if req.method ≠ .post ∨ req.target ≠ target ∨ req.rawBody.isNone then
    throw .invalidInput
  let caller ← checkServer p api now req metadata .mandatory
  if caller ≠ issuer then throw .unsupportedIssuer
  let token : TokenRef := ⟨caller, notice.jti⟩
  let matchToken := fun row : Revoked => row.token == token
  let bound := notice.exp.toNat + p.revokeSkew
  if (rows.find matchToken).isSome then return rows
  rows.add ⟨token, bound⟩

def receiveRevocation (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (notice : Revocation) : Except Error (Resource f p) := do
  let revoked ← recordRevocation p api r.revoked s.now req notice p.revokeEndpoint
    p.personServer .person
  return { r with revoked }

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

def validateResourceCredential (p : Profile) (api : Interface f) (r : Resource f p)
    (now : Time) (req : Request f) (token : Jwt f) : Except Error (Presented f) := do
  let key ← match token.claims with
    | .person c => pure c.bound.key
    | .auth c => pure c.bound.key
    | _ => throw .personTokenRequired
  let presented ← validatePresented api now p.resource key token
  if presented.bound.identity.ps ≠ p.personServer then throw .unsupportedIssuer
  checkRevoked r now presented.common.ref
  validateHttp p api now req key p.additional .optional
  return presented

def rememberSubject (r : Resource f p) (identity : Identity) : Except Error (Resource f p) := do
  let subject := identity.subject
  if (r.subjects.find (· == subject)).isSome then return r
  let subjects ← r.subjects.add subject
  return {r with subjects}

def acceptScope (api : Interface f) (scope : Option f.Scope) (op : Operation) : Bool :=
  match scope with
  | none => true
  | some value => (api.scopeOK value op).decide

def checkDocument (api : Interface f) (reference : R3Ref)
    (document : Document f) : Except Error Unit := do
  if document.reference ≠ reference ∨ !(api.documentOK document).decide then throw .invalidDocument
  return ()

def addProposal (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (call : Call f) (delivery : Delivery) :
    Except Error (Resource f p × ResourceReply f) := do
  let some document := api.createProposal call | throw .invalidDocument
  checkDocument api document.reference document
  let .proposal stored := document.description | throw .invalidDocument
  if call.operation ≠ stored.operation ∨ !(api.parametersOK call stored).decide then
    throw .invalidDocument
  if (p.classReference.map (fun ref =>
      ref.digest == document.reference.digest || ref.uri == document.reference.uri)).getD false then
    throw .invalidDocument
  if (r.jobs.find fun job => job.document.reference.digest == document.reference.digest ||
      job.document.reference.uri == document.reference.uri ||
      (delivery == .hold202 && job.delivery == .hold202 && job.pending == s.pending)).isSome then
    throw .capacity
  let deadline := min a.common.exp (expiresAt s.now p.limits.pendingTTL)
  let proposal := ⟨document.reference, document.bytes, stored⟩
  let job : Job f := ⟨proposal, call, delivery, s.pending, deadline, a.common.exp, a.common.ref,
    a.bound.identity, a.bound.key, a.account, .waiting⟩
  let jobs ← r.jobs.add job
  let pending := match delivery with
    | .retry401 => none
    | .hold202 => some (⟨p.resource, s.pending, p.limits.retryAfter⟩ : Pending)
  return ({r with jobs}, .challenge
    (makeChallenge p api s (.auth a) (some document.reference) a.scope a.account) pending)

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
    | .completed token _ _ _ => token == key).isSome

def consume (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (job : Job f) (retry : Option (Call f)) :
    Except Error (Resource f p × ResourceReply f) :=
  let key := a.common.ref
  match job.status with
  | .waiting =>
    if !isLive s.now job.deadline then
      let jobs := r.jobs.change (fun row => row.document.reference == job.document.reference)
        {job with status := .expired}
      .ok ({r with jobs}, .failed .pendingExpired)
    else if usedGrant r.jobs key then .error .gone
    else
      let result := api.execute (retry.getD job.call)
      let configured := expiresAt s.now p.limits.resultTTL
      let hold := match job.delivery with
        | .retry401 => configured
        | .hold202 => max a.common.exp configured
      let completed := { job with status := .completed key a.common.exp hold result }
      let jobs := r.jobs.change (fun row => row.document.reference == job.document.reference) completed
      .ok ({r with jobs}, .result (.executed result))
  | .expired => .error .gone
  | .completed used _ retention result =>
    if p.retry ≠ .retainedResult ∨ key ≠ used ∨ retention.toNat < s.now.toNat then
      .error .gone
    else .ok (r, .result (.retained result))

def complete (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (a : AuthClaims f) (g : Grant) (job : Job f) (retry : Option (Call f)) :
    Except Error (Resource f p × ResourceReply f) := do
  checkCompletion api a g job retry
  checkRevoked r s.now job.base
  consume p api r s a job retry

def authorizeResource (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) (requested : Option OperationSet) (scope : Option f.Scope)
    (account : Option Name) : Except Error (Resource f p × ResourceReply f) := do
  if req.method ≠ .post ∨ req.target ≠ p.authorizationEndpoint then throw .invalidInput
  let token ← jwtKey req
  let .person person ← validateResourceCredential p api r s.now req token
    | throw .personTokenRequired
  if let some ops := requested then
    if ¬ setBound p ops then throw .capacity
    let some reference := p.classReference | throw .invalidDocument
    let some doc := api.loadDocument reference | throw .invalidDocument
    checkDocument api reference doc
    let .class source := doc.description | throw .invalidDocument
    if ¬ setBound p source then throw .capacity
    if !narrows ops source || !narrows source ops then throw .missingGrant
  if scope.isNone ∧ p.classReference.isNone then throw .invalidInput
  let r ← rememberSubject r person.bound.identity
  return (r, .challenge (makeChallenge p api s (.person person) p.classReference scope account) none)

def resourceAction (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) : Except Error (Resource f p × ResourceReply f) := do
  if req.target.authority ≠ p.resource then throw .invalidInput
  match req.body with
  | .revoke notice =>
    let updated ← receiveRevocation p api r s req notice
    return (updated, .revoked)
  | .fetch uri =>
    if req.method ≠ .get ∨ req.target.path ≠ uri ∨ req.rawBody.isSome then throw .invalidInput
    let issuer ← checkServer p api s.now req .person .optional
    if issuer ≠ p.personServer then throw .unsupportedIssuer
    if let some job := r.jobs.find (fun row => row.document.reference.uri == uri) then
      return (r, .document job.document.toDocument)
    let some reference := p.classReference | throw .gone
    if reference.uri ≠ uri then throw .gone
    let some doc := api.loadDocument reference | throw .gone
    checkDocument api reference doc
    return (r, .document doc)
  | .authorize scope account =>
    authorizeResource p api r s req none scope account
  | .authorizeOperations ops scope account =>
    authorizeResource p api r s req (some ops) scope account
  | .invoke call =>
    let token ← jwtKey req
    let presented ← validateResourceCredential p api r s.now req token
    let .auth a := presented | do
      let some reference := p.classReference | throw .missingGrant
      let r ← rememberSubject r presented.bound.identity
      return (r, .challenge (makeChallenge p api s presented (some reference) none none) none)
    let r ← rememberSubject r a.bound.identity
    if !acceptScope api a.scope call.operation then throw .missingGrant
    match a.grant with
    | none =>
      if a.scope.isNone ∨ p.classReference.isSome then throw .missingGrant
      return (r, .result (.executed (api.execute call)))
    | some g =>
      if ¬ grantBound p g then throw .capacity
      if p.classReference = some g.reference then
        if approvedOperation g call.operation then return (r, .result (.executed (api.execute call)))
        if ¬ perCallOperation g call.operation then throw .missingGrant
        addProposal p api r s a call (api.chooseDelivery call)
      else
        let some job := r.jobs.find fun row => row.document.reference.digest == g.reference.digest
          | throw .gone
        if job.delivery ≠ .retry401 then throw .gone
        complete p api r s a g job (some call)
  | .resourcePoll pending =>
    if req.method ≠ .get ∨ req.rawBody.isSome ∨ req.target.path ≠ pending then throw .invalidInput
    let token ← jwtKey req
    let .auth a ← validateResourceCredential p api r s.now req token | throw .missingGrant
    let r ← rememberSubject r a.bound.identity
    let some g := a.grant | throw .missingGrant
    if ¬ grantBound p g then throw .capacity
    let some job := r.jobs.find fun row => row.delivery == .hold202 && row.pending == pending
      | throw .gone
    complete p api r s a g job none
  | _ => throw .invalidInput

def Resource.step (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (request : Request f) : Resource f p × ResourceReply f :=
  let live := r.tick s.now
  match resourceAction p api live s request with
  | .ok reply => reply
  | .error error => (live, .failed error)

def checkAgentCredential (p : Profile) (api : Interface f) (now : Time)
    (req : Request f) (bodyCoverage : BodyCoverage) : Except Error AgentClaims := do
  let token ← jwtKey req
  let .agent a := token.claims | throw .invalidJwt
  validateJwt api now .agent .agent token
  if a.common.iss ≠ p.agentProvider then throw .unsupportedIssuer
  if let some person := a.ps then
    if !(api.issuerOK person).decide then throw .invalidJwt
  validateHttp p api now req a.key [] bodyCoverage
  return a

def validatePersonServerAgent (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (bodyCoverage : BodyCoverage) : Except Error AgentClaims := do
  let agent ← checkAgentCredential p api now req bodyCoverage
  if isRevoked ps.revoked now agent.common.ref then throw .revokedJwt
  return agent

def receivePersonServerRevocation (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (notice : Revocation) : Except Error (PersonServer f p) := do
  let some endpoint := p.personRevokeEndpoint | throw .invalidInput
  let some input := req.signature | throw .invalidSignature
  let .server _ metadata _ := input.key | throw .unsupportedScheme
  let issuer ← match metadata with
    | .agent => pure p.agentProvider
    | .resource => pure p.resource
    | _ => throw .unsupportedIssuer
  let revoked ← recordRevocation p api ps.revoked now req notice endpoint issuer metadata
  return { ps with revoked }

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

def makeGrant (p : Profile) (api : Interface f) (reference : R3Ref)
    (d : Document f) : Except Error Grant := do
  checkDocument api reference d
  match d.description with
  | .class source =>
    if ¬ setBound p source then throw .capacity
    let g := {api.classGrant source with reference}
    if ¬ grantBound p g then throw .capacity
    if !narrows g.granted source ||
        !(g.perCall.map (fun ops => narrows ops source)).getD true then throw .missingGrant
    return g
  | .proposal call =>
    let g : Grant := ⟨reference, ⟨call.operation.vocabulary, [call.operation.id]⟩, none⟩
    if ¬ grantBound p g then throw .capacity
    return g
  | .release .. => throw .invalidDocument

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

def pollApproval (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (pending : Name) : Except Error (PersonServer f p × PersonReply f) := do
  if req.method ≠ .get ∨ req.rawBody.isSome ∨ req.target.path ≠ pending then throw .invalidInput
  let agent ← validatePersonServerAgent p api ps s.now req .optional
  let some approval := ps.approvals.find (fun row => row.pending == pending) | throw .gone
  if approval.owner ≠ agent.key ∨ approval.ownerSubject ≠ agent.sub then throw .wrongKey
  let remaining := {ps with approvals := ps.approvals.keep fun row => row.pending != pending}
  if isRevoked ps.revoked s.now approval.challenge.common.ref then
    return (remaining, .failed .revokedResourceToken)
  let some decision := approval.status |
    return (ps, .pending ⟨p.personServer, pending, p.limits.retryAfter⟩)
  match decision with
  | .deny => return (remaining, .failed .denied)
  | .approve =>
    if !isLive s.now approval.presentedExpiry then
      return (remaining, .failed .expiredPresentedToken)
    let challenge := approval.challenge
    if !isLive s.now challenge.common.exp then
      return (remaining, .failed .expiredResourceToken)
    let some reference := challenge.r3 | throw .invalidResourceToken
    let op := approval.operation
    let grant : Grant := ⟨reference, ⟨op.vocabulary, [op.id]⟩, none⟩
    return (remaining, ← issueAuth p api s agent challenge approval.presentedExpiry (some grant))

def issueContext (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) :
    Except Error (AgentClaims × ResourceClaims f × Presented f) := do
  if req.method ≠ .post ∨ req.target ≠ p.authEndpoint ∨ req.rawBody.isNone then
    throw .invalidInput
  let agent ← validatePersonServerAgent p api ps s.now req .mandatory
  let (c, presented) ← presentedForIssue p api s.now agent issue
  if isRevoked ps.revoked s.now c.common.ref then throw .revokedResourceToken
  if c.loginHint ≠ issue.loginHint then throw .invalidResourceToken
  if let some scope := c.scope then
    if api.authorizeScope issue scope = .deny then throw .denied
  return (agent, c, presented)

def personIssue (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) (issue : Issue f) : Except Error (PersonServer f p × PersonReply f) := do
  let (agent, c, presented) ← issueContext p api ps s req issue
  let originalExpiry := presented.common.exp
  let some reference := c.r3 | return (ps, ← issueAuth p api s agent c originalExpiry none)
  let some doc := api.loadDocument reference | throw .invalidDocument
  let grant ← makeGrant p api reference doc
  match doc.description with
  | .class _ =>
    if api.consent issue doc = .deny then throw .denied
    return (ps, ← issueAuth p api s agent c originalExpiry (some grant))
  | .proposal proposed =>
    if api.consent issue doc = .deny then throw .denied
    let .auth auth := presented | throw .invalidPresentedToken
    let some original := auth.grant | throw .invalidPresentedToken
    if ¬ grantBound p original ∨ ¬ perCallOperation original proposed.operation ∨
        !acceptScope api auth.scope proposed.operation then throw .invalidPresentedToken
    if (ps.approvals.find (fun row => row.pending == s.pending)).isSome then throw .capacity
    let deadline := expiresAt s.now p.limits.pendingTTL
    let approvals ← ps.approvals.add
      ⟨c, originalExpiry, ⟨doc.reference, doc.bytes, proposed⟩, agent.key, agent.sub, s.pending,
        deadline, none⟩
    return ({ps with approvals}, .pending ⟨p.personServer, s.pending, p.limits.retryAfter⟩)
  | .release .. => throw .invalidDocument

def personAction (p : Profile) (api : Interface f) (ps : PersonServer f p) (s : Stamp)
    (req : Request f) : Except Error (PersonServer f p × PersonReply f) := do
  if req.target.authority ≠ p.personServer then throw .invalidInput
  match req.body with
  | .revoke notice =>
    let updated ← receivePersonServerRevocation p api ps s.now req notice
    return (updated, .revoked)
  | .issue issue => personIssue p api ps s req issue
  | .personPoll pending => pollApproval p api ps s req pending
  | _ => throw .invalidInput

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

end AAuth
