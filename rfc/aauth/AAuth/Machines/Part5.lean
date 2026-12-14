module

public import AAuth.Machines.Part4

@[expose] public section

namespace AAuth

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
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

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6:
  6.  Resource Access

     An agent calls a resource with a signed request.  The resource serves
     it, or answers with an AAuth-Requirement header naming what it needs
     first Section 11.6.  This section defines the four requirements a
     resource can raise, in the order they ask more of the agent, followed
     by the session token, the authorization endpoint, and the resource
     token.

     +==============+========+=====================+====================+
     | Requirement  | Status | The resource needs  | The agent          |
     +==============+========+=====================+====================+
     | agent-token  | 401    | the agent's         | presents its agent |
     |              |        | identity            | token Section 6.1  |
     +--------------+--------+---------------------+--------------------+
     | interaction  | 202    | the person, at the  | directs the person |
     |              |        | resource's own page | there and polls    |
     |              |        |                     | Section 6.2        |
     +--------------+--------+---------------------+--------------------+
     | person-token | 401    | the person's        | obtains a person   |
     |              |        | identity            | token from its PS  |
     |              |        |                     | Section 6.4        |
     +--------------+--------+---------------------+--------------------+
     | auth-token   | 401 or | consent or policy   | takes the enclosed |
     |              | 202    | for a scope         | resource token to  |
     |              |        |                     | its PS Section 6.5 |
     +--------------+--------+---------------------+--------------------+

                                   Table 2

     The first two involve no person server: the resource decides on the
     agent's identity, or runs its own consent and issues a session token
     Section 6.3.  The last two need the agent's PS.  An agent with no PS
     cannot obtain a person token, so agent-token and interaction are the
     whole of what is available to it.

     A resource MAY handle authorization itself for any request,
     regardless of whether the agent has a PS, and MAY apply different
     requirements to different endpoints.

draft-hardt-oauth-aauth-protocol-11 6.4:
  6.4.  Person Token Required

     A resource that needs to know which person the agent acts for, and
     has not verified a person token on the request, answers with 401 and
     requirement=person-token:

     HTTP/1.1 401 Unauthorized
     AAuth-Requirement: requirement=person-token

     The header carries no parameters.  The agent obtains a person token
     for this resource from its PS Section 7.1 and retries, presenting it
     via the Signature-Key header in place of its agent token
     Section 7.1.3.  A resource MUST answer a request to its authorization
     endpoint that carries no person token this way Section 6.6, and MAY
     use it on any other endpoint where it requires the person's identity
     before serving a request.

     An agent with no person server cannot satisfy this requirement and
     surfaces it as an error Section 11.6.2.

draft-hardt-oauth-aauth-protocol-11 6.7:
  6.7.  Resource Token

     A resource token is what a resource hands the agent to carry to the
     agent's PS.  It binds the resource's identity, the person's identity,
     the agent's signing key, and the requested scope, so that the PS or
     AS issuing the auth token knows exactly what was asked, by whom, for
     whom.

     A resource MUST verify a person token Section 7.1.4 or an auth token
     Section 9.4.3 on the request before it issues a resource token: the
     token's ps, sub, and presented_jti are copied from the token the
     request carried.  On the authorization endpoint that is the person
     token; on any other endpoint it is whichever the request carried.  A
     resource that has verified neither MUST challenge with
     requirement=person-token Section 6.4 instead.

     The resource sets aud to the party that will redeem the token:

     *  aud = the AS URL when the resource has its own access server
        (four-party)
     *  aud = the iss of the person token the resource verified when it
        has none (three-party)

draft-hardt-oauth-aauth-protocol-11 6.5:
  6.5.  Auth Token Required

     A resource that needs consent or policy for a scope answers with 401,
     requirement=auth-token, and a resource-token parameter carrying a
     resource token JWT Section 6.7.1:

     HTTP/1.1 401 Unauthorized
     AAuth-Requirement: requirement=auth-token; resource-token="eyJ..."

     A resource MUST use requirement=auth-token when an auth token is
     required, and the header MUST include the resource-token parameter.
     The agent MUST extract and verify the resource token Section 6.7.3
     and present it to its PS's auth token endpoint Section 7.2 to obtain
     an auth token.  It then retries, presenting the auth token via
     Signature-Key Section 9.4.2.

     A resource issues a resource token only after verifying a person
     token or an auth token on the request Section 6.7.  A request that
     carried neither is answered with requirement=person-token instead.  A
     resource MAY also send 402 Payment Required with the same header when
     payment is additionally required Section 11.6.

     A resource MAY return requirement=auth-token with a new resource
     token to a request that already carries an auth token, when the
     request needs more authorization than the token provides.  Agents
     MUST be prepared for this step-up at any time.

draft-hardt-aauth-r3-00 11.1:
  11.1.  R3 Document Access Restriction

     A party fetching r3_uri MUST sign the request with an HTTP Message
     Signature as a server in its own right, under the jwks_uri scheme
     with id set to its issuer ([I-D.hardt-oauth-aauth-protocol], Keying
     Material).  The resource MUST verify the signature and MUST reject
     any request whose signer, identified by id, is not a party entitled
     to that document.  Two parties are:

     *  the AS named in the aud of a resource token carrying that r3_uri;
        and
     *  the PS named in the ps claim of that resource token: the issuer of
        the person token the resource verified before issuing it, or on a
        step-up or per-call challenge the ps of the auth token it verified
        ([I-D.hardt-oauth-aauth-protocol], Resource Token Structure).

     In three-party access these are the same party — aud is the PS.  In
     four-party access both fetch, and for different reasons: the AS reads
     operations to evaluate policy, the PS reads display to render consent
     Section 8.  Any other signer MUST be rejected.

     Agent opacity — the agent carries the hash of a document it cannot
     read — depends entirely on this restriction.  A resource that does
     not require the signature, or that accepts signatures from other
     keys, lets an agent follow the r3_uri in its resource token and read
     the document.  Implementations SHOULD verify the restriction during
     deployment testing.
-/
def resourceAction (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (req : Request f) : Except Error (Resource f p × ResourceReply f) :=
  resourceActionScanning p api r s req

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 6:
  6.  Resource Access

     An agent calls a resource with a signed request.  The resource serves
     it, or answers with an AAuth-Requirement header naming what it needs
     first Section 11.6.  This section defines the four requirements a
     resource can raise, in the order they ask more of the agent, followed
     by the session token, the authorization endpoint, and the resource
     token.

     +==============+========+=====================+====================+
     | Requirement  | Status | The resource needs  | The agent          |
     +==============+========+=====================+====================+
     | agent-token  | 401    | the agent's         | presents its agent |
     |              |        | identity            | token Section 6.1  |
     +--------------+--------+---------------------+--------------------+
     | interaction  | 202    | the person, at the  | directs the person |
     |              |        | resource's own page | there and polls    |
     |              |        |                     | Section 6.2        |
     +--------------+--------+---------------------+--------------------+
     | person-token | 401    | the person's        | obtains a person   |
     |              |        | identity            | token from its PS  |
     |              |        |                     | Section 6.4        |
     +--------------+--------+---------------------+--------------------+
     | auth-token   | 401 or | consent or policy   | takes the enclosed |
     |              | 202    | for a scope         | resource token to  |
     |              |        |                     | its PS Section 6.5 |
     +--------------+--------+---------------------+--------------------+

                                   Table 2

     The first two involve no person server: the resource decides on the
     agent's identity, or runs its own consent and issues a session token
     Section 6.3.  The last two need the agent's PS.  An agent with no PS
     cannot obtain a person token, so agent-token and interaction are the
     whole of what is available to it.

     A resource MAY handle authorization itself for any request,
     regardless of whether the agent has a PS, and MAY apply different
     requirements to different endpoints.

draft-hardt-oauth-aauth-protocol-11 6.5:
  6.5.  Auth Token Required

     A resource that needs consent or policy for a scope answers with 401,
     requirement=auth-token, and a resource-token parameter carrying a
     resource token JWT Section 6.7.1:

     HTTP/1.1 401 Unauthorized
     AAuth-Requirement: requirement=auth-token; resource-token="eyJ..."

     A resource MUST use requirement=auth-token when an auth token is
     required, and the header MUST include the resource-token parameter.
     The agent MUST extract and verify the resource token Section 6.7.3
     and present it to its PS's auth token endpoint Section 7.2 to obtain
     an auth token.  It then retries, presenting the auth token via
     Signature-Key Section 9.4.2.

     A resource issues a resource token only after verifying a person
     token or an auth token on the request Section 6.7.  A request that
     carried neither is answered with requirement=person-token instead.  A
     resource MAY also send 402 Payment Required with the same header when
     payment is additionally required Section 11.6.

     A resource MAY return requirement=auth-token with a new resource
     token to a request that already carries an auth token, when the
     request needs more authorization than the token provides.  Agents
     MUST be prepared for this step-up at any time.

draft-hardt-oauth-aauth-protocol-11 6.5.1:
  6.5.1.  Deferred Delivery

     A resource MAY instead deliver the same requirement as a 202 Accepted
     deferred response Section 11.8, holding the invocation rather than
     requiring the agent to retry it:

     HTTP/1.1 202 Accepted
     Location: /pending/f7a3b9c
     Retry-After: 5
     Cache-Control: no-store
     AAuth-Requirement: requirement=auth-token; resource-token="eyJ..."

     {
       "status": "pending"
     }

     The agent obtains an auth token exactly as in the 401 case, then
     polls the pending URL with signed GET requests, presenting the auth
     token via Signature-Key once it holds one.  The resource executes the
     held invocation on the first poll that presents a valid auth token
     and answers with the invocation's response.

     Completion consumes the pending record.  The resource MUST retain the
     record, with the invocation's result, at least until the auth token's
     exp, and MUST answer a repeated presentation of the same auth token
     at the pending URL from that result rather than executing again: a
     response can be lost in transit, and the agent cannot otherwise tell
     "not executed" from "executed, response lost".  The record is keyed
     by the auth token's jti.  If the resource token expires before the
     agent obtains an auth token, the resource MAY include a fresh one in
     the AAuth-Requirement header of a later poll response.

     Which delivery to use is the resource's choice, per invocation.  The
     401 needs no state and works on any transport; the 202 suits a
     resource that can hold the invocation.  Agents MUST support both.

draft-hardt-oauth-aauth-protocol-11 6.7:
  6.7.  Resource Token

     A resource token is what a resource hands the agent to carry to the
     agent's PS.  It binds the resource's identity, the person's identity,
     the agent's signing key, and the requested scope, so that the PS or
     AS issuing the auth token knows exactly what was asked, by whom, for
     whom.

     A resource MUST verify a person token Section 7.1.4 or an auth token
     Section 9.4.3 on the request before it issues a resource token: the
     token's ps, sub, and presented_jti are copied from the token the
     request carried.  On the authorization endpoint that is the person
     token; on any other endpoint it is whichever the request carried.  A
     resource that has verified neither MUST challenge with
     requirement=person-token Section 6.4 instead.

     The resource sets aud to the party that will redeem the token:

     *  aud = the AS URL when the resource has its own access server
        (four-party)
     *  aud = the iss of the person token the resource verified when it
        has none (three-party)
-/
def Resource.step (p : Profile) (api : Interface f) (r : Resource f p) (s : Stamp)
    (request : Request f) : Resource f p × ResourceReply f :=
  let live := r.tick s.now
  match resourceAction p api live s request with
  | .ok reply => reply
  | .error error => (live, .failed error)

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.2:
  7.2.  Content Addressing

     The R3 hash (r3_s256) is computed as the SHA-256 hash of the bytes of
     the R3 document as served by the resource, base64url-encoded without
     padding.

     The resource's serialization is the document.  There is no
     canonicalization step — verifiers hash the bytes received over the
     wire, not a normalized form.  Resources MUST serialize the R3
     document once and serve those exact bytes verbatim on every request
     for the same r3_uri.  Re-serialization between hash computation and
     serving (e.g. middleware that parses and re-stringifies JSON, CDN
     minification, response framework helpers that reorder keys) will
     produce different bytes and break hash verification.  Resources that
     build R3 documents on the fly SHOULD persist the serialized bytes
     (e.g. in a key-value store keyed by r3_uri or r3_s256) rather than
     re-build the document per request.

     The r3_s256 hash is the document's identity, not the URI.  The AS
     caches documents by hash.  If a resource updates the document at the
     same URI, existing auth tokens still reference the previous hash
     (which the AS has cached).  New resource tokens reference the new
     hash.  This enables:

     *  *Infinite caching by the AS.* A document that verifies against its
        hash need never be re-fetched.
     *  *Permanent audit records.* An auth token carrying r3_s256
        identifies the exact authorization semantics that were approved,
        regardless of subsequent changes at the same URI.

draft-hardt-aauth-r3-00 8.1:
  8.1.  Issuer Processing

     When the issuer of the auth token receives a resource token
     containing r3_uri and r3_s256, it MUST:

     1.  Verify the resource token, and the presented_token sent with it,
         per ([I-D.hardt-oauth-aauth-protocol], Resource Token
         Verification).
     2.  Fetch the R3 document at r3_uri.  The issuer MAY use a cached
         copy if the cache entry was stored with the same r3_s256 value.
     3.  Compute the SHA-256 hash of the bytes received and compare it to
         r3_s256.  If the hashes do not match, the issuer MUST reject the
         resource token.
     4.  Record r3_uri and r3_s256 in its audit log alongside the token
         issuance event, the timestamp, ps and sub from the resource
         token, agent_jkt from the resource token, and the agent
         identifier.
     5.  Use the operations section for policy evaluation.
     6.  Include r3_uri, r3_s256, r3_granted, and (if applicable)
         r3_per_call in the issued auth token.

     The agent identifier in step 4 does not come from the resource token.
     No token a resource issues carries one
     ([I-D.hardt-oauth-aauth-protocol], Why No Agent Identifier Reaches a
     Resource): the resource token binds to the agent's key through
     agent_jkt and names the person through ps and sub.  The issuer takes
     the agent identifier from the sub of an agent token.  In three-party
     access that is the agent token that signed the token request
     ([I-D.hardt-oauth-aauth-protocol], Auth Token Request).  In four-
     party access it is the agent_token the PS is REQUIRED to send

     alongside the resource token ([I-D.hardt-oauth-aauth-protocol], PS-
     to-AS Token Request); the PS is the only caller of an AS token
     endpoint ([I-D.hardt-oauth-aauth-protocol], PS-AS Federation), so the
     AS always has one.  Where the request also carries a subagent_token,
     that token's sub is the agent the auth token is bound to and is the
     identifier the issuer records; the other agent token's sub is its
     parent, and an issuer that distinguishes them SHOULD record both.
-/
/-- The PS signs a bodyless GET for the reference on the configured resource. -/
def documentFetchRequest (p : Profile) (now : Time)
    (sign : Time → Request f → Option (SignatureInput f)) (reference : R3Ref) : Request f :=
  let request : Request f :=
    ⟨.get, ⟨p.resource, reference.uri⟩, none, none, none, .fetch reference.uri⟩
  { request with signature := sign now request }

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 11.1:
  11.1.  R3 Document Access Restriction

     A party fetching r3_uri MUST sign the request with an HTTP Message
     Signature as a server in its own right, under the jwks_uri scheme
     with id set to its issuer ([I-D.hardt-oauth-aauth-protocol], Keying
     Material).  The resource MUST verify the signature and MUST reject
     any request whose signer, identified by id, is not a party entitled
     to that document.  Two parties are:

     *  the AS named in the aud of a resource token carrying that r3_uri;
        and
     *  the PS named in the ps claim of that resource token: the issuer of
        the person token the resource verified before issuing it, or on a
        step-up or per-call challenge the ps of the auth token it verified
        ([I-D.hardt-oauth-aauth-protocol], Resource Token Structure).

     In three-party access these are the same party — aud is the PS.  In
     four-party access both fetch, and for different reasons: the AS reads
     operations to evaluate policy, the PS reads display to render consent
     Section 8.  Any other signer MUST be rejected.

     Agent opacity — the agent carries the hash of a document it cannot
     read — depends entirely on this restriction.  A resource that does
     not require the signature, or that accepts signatures from other
     keys, lets an agent follow the r3_uri in its resource token and read
     the document.  Implementations SHOULD verify the restriction during
     deployment testing.
-/
/-- A synchronous, typed document transport. The PS supplies a signer and the
    document reaches it only through the checked resource fetch endpoint. -/
def Interface.withResourceFetch (api : Interface f) (p : Profile) (r : Resource f p)
    (now : Time) (sign : Time → Request f → Option (SignatureInput f)) : Interface f :=
  { api with loadDocument := fun reference =>
      match (r.step p api ⟨now, 0, 0, 0⟩ (documentFetchRequest p now sign reference)).2 with
      | .document document => some document
      | _ => none }

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.

draft-hardt-oauth-aauth-protocol-11 5.3.1:
  5.3.1.  Agent Token Structure

     An agent token is a JWT with typ: aa-agent+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: Agent provider URL
     *  dwk: aauth-agent.json
     *  cnf: jwk is the agent's public key
     *  exp: Agent tokens SHOULD NOT have a lifetime exceeding 24 hours.

     Required payload claims specific to agent tokens: - sub: Agent
     identifier (stable across key rotations)

     Optional payload claims: - ps: The HTTPS URL of the agent's person
     server.  Configured per agent instance.  When present, it tells a
     resource that the agent has a person server and which one, before the
     resource has verified a person token — enough to decide whether to
     challenge for one.  The PS of an issued authorization is the iss of
     the person token the resource verified Section 7.1.2, not this claim.
     This claim is distinct from iss (which identifies the agent provider
     that issued the token). - parent_agent: Sub-agent marker
     Section 10.2.  When present, the agent is a sub-agent and the value
     is the identifier of its parent agent.  A sub-agent MUST NOT request
     authorization directly; its parent obtains auth tokens on its behalf
     Section 10.2.

     Agent providers MAY include additional claims in the agent token.
     Companion specifications may define additional claims for use by PSes
     or ASes in policy evaluation — for example, software attestation,
     platform integrity, secure enclave status, workload identity
     assertions, or software publisher identity.  PSes and ASes MUST
     ignore unrecognized claims.

draft-hardt-oauth-aauth-protocol-11 5.3.3:
  5.3.3.  Agent Token Verification

     Verify the agent token per Section 11.5.2, with typ aa-agent+jwt and
     dwk aauth-agent.json, then:

     1.  Verify cnf.jwk matches the key used to sign the HTTP request.
     2.  If ps is present, verify it is a valid HTTPS URL conforming to
         the Server Identifier requirements.
     3.  If parent_agent is present, verify it is a valid agent identifier
         — the parent agent.  Its presence marks this as a sub-agent's
         token Section 10.2; the PS additionally enforces the single-level
         rule Section 10.2 when such a token signs a request.

draft-hardt-oauth-aauth-protocol-11 7.2.1:
  7.2.1.  Auth Token Request

     The agent MUST make a signed POST to the PS's auth_token_endpoint
     with an HTTP Sig Section 11.3, presenting its agent token via the
     Signature-Key header under the jwt scheme.

     *Request parameters:*

     *  resource_token (REQUIRED): The resource token.

     *  presented_token (REQUIRED): The token the agent presented to the
        resource that issued resource_token, whose jti the resource
        token's presented_jti names Section 6.7.1: the person token on the
        first challenge of a grant, or the auth token on a step-up or per-
        call challenge.  The PS verifies it against the resource token
        Section 6.7.2 and, in four-party, passes it to the AS
        Section 9.1.1.  Its exp bounds the auth token issued
        Section 9.4.1.
     *  upstream_token (OPTIONAL): The person token or auth token the
        calling agent presented to the requester, used in call chaining
        Section 10.1.1.  The PS MUST verify it per Section 9.4.5.
     *  subagent_token (OPTIONAL): A sub-agent's agent token, present when
        a parent agent requests authorization on behalf of one of its sub-
        agents Section 10.2.  The signing agent (the parent) MUST be named
        by the subagent_token's parent_agent.
     *  justification (OPTIONAL): A Markdown string declaring why access
        is being requested.  The PS SHOULD present it to the user during
        consent, MUST present it as agent-asserted content Section 7.4,
        and MUST sanitize it before rendering.  The PS MAY log it.  It is
        also the text the user's clarification questions are asked about
        Section 7.5.  This document does not yet define a section
        structure for the value Section 3.
     *  login_hint (OPTIONAL): Hint about who to authorize, per
        [OpenID.Core] Section 3.1.2.1.  When the resource token carries a
        login_hint Section 6.7.1 the agent sends that value unchanged.
     *  tenant (OPTIONAL): Tenant identifier, per OpenID Connect
        Enterprise Extensions 1.0 [OpenID.Enterprise].
     *  domain_hint (OPTIONAL): Domain hint, per OpenID Connect Enterprise
        Extensions 1.0 [OpenID.Enterprise].
     *  prompt (OPTIONAL): Space-delimited, case-sensitive list of values
        specifying whether the PS prompts the user for reauthentication
        and consent, per [OpenID.Core] Section 3.1.2.1.  Defined values:
        none, login, consent, select_account.
     *  platform (OPTIONAL): Identifier for the runtime platform the agent
        runs on.  The value MUST be from the AAuth Platform Value Registry
        Section 15.10.  Describes where the agent runs, not what security
        measures apply there.  For display at the consent screen and the
        connected-agents dashboard.  Agent-attested.
     *  device (OPTIONAL): Short human-readable string identifying the
        device or browser, for display so users can distinguish entries in
        their connected-agents dashboard (e.g., Chrome on macOS, Pixel 8
        (App)).  Opaque to receivers.  MUST consist of UTF-8 printable
        characters only and MUST NOT exceed 64 characters.  Agents MUST
        NOT include personally identifying information beyond what the
        user has chosen.  Agent-attested.
     *  capabilities (OPTIONAL): An array of capability values
        Section 11.7 the agent can handle for this request, the body
        equivalent of the AAuth-Capabilities header, which is not used on

        PS endpoints.  Within a mission, if omitted, the PS uses the
        values captured at approval Section 8.2; if present, it refreshes
        them for this request.

     *Example request:*

     POST /token HTTP/1.1
     Host: ps.example
     Content-Type: application/json
     Prefer: wait=45
     Signature-Key: sig=jwt;jwt="eyJhbGc..."

     {
       "resource_token": "eyJhbGc...",
       "presented_token": "eyJhbGc...",
       "justification": "Find available meeting times"
     }

draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.
-/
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

/- States no RFC rule: the same machine step with its work counted, or a helper of a step; the draft text is quoted on the step it serves. -/
def validatePersonServerAgentScanning [Monad m] [MonadExceptOf Error m] [Scan m]
    (p : Profile) (api : Interface f) (ps : PersonServer f p)
    (now : Time) (req : Request f) (bodyCoverage : BodyCoverage) : m AgentClaims := do
  Scan.visits fun _ => httpRequestVisitBound p.limits.components
  let agent ← fromExcept (checkAgentCredential p api now req bodyCoverage)
  Scan.visits fun _ => ps.revoked.rows.length
  if isRevoked ps.revoked now agent.common.ref then throw .revokedJwt
  return agent


end AAuth
