module

public import AAuth.Model.Part7

@[expose] public section

namespace AAuth

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.5.1:
  11.5.1.  Common JWT Claims

     Header:

     *  alg: Signing algorithm, per Section 11.3.1.  A fully-specified
        identifier is REQUIRED; Ed25519 is RECOMMENDED.  Implementations
        MUST NOT accept none, the polymorphic EdDSA identifier, or any
        symmetric algorithm.
     *  typ: The token type, aa-<type>+jwt.  A recipient MUST check typ
        before acting on any AAuth JWT Section 13.11.
     *  kid: Key identifier of the issuer's signing key in its JWKS.

     Payload:

     *  iss: The issuer's server identifier Section 11.1.1.
     *  dwk: The issuer's well-known metadata document name, for key
        discovery ([I-D.hardt-httpbis-signature-key]).
     *  jti: Unique token identifier for replay detection, audit, and
        revocation Section 11.12.
     *  iat: Issued-at timestamp.  REQUIRED.  Not a validity check
        Section 11.5.2.
     *  exp: Expiration timestamp.  Lifetime limits are stated per token
        type.
     *  cnf: Confirmation claim ([RFC7800]) with jwk containing the public
        key the token is bound to.  The JWK MUST carry a fully-specified
        alg member Section 11.3.1.  A resource token carries agent_jkt in
        place of cnf Section 6.7.1.
-/
def stamped (stamp : Stamp) (kind : TokenKind) (metadata : Metadata)
    (issuer : Name) (exp : Time) : Common :=
  ⟨kind, metadata, .ed25519, stamp.kid, issuer, stamp.jti, stamp.now, exp⟩

/- States no RFC rule: an operation set is within the model's capacity bound. -/
def setBound (p : Profile) (ops : OperationSet) : Prop :=
  ops.operations.length ≤ p.limits.operations

instance (p : Profile) (ops : OperationSet) : Decidable (setBound p ops) :=
  decidable_of_iff (listFits p.limits.operations ops.operations = true) (list_fits_exact _ _)

/- States no RFC rule: a grant is within the model's capacity bound. -/
def grantBound (p : Profile) (g : Grant) : Prop :=
  setBound p g.granted ∧ (g.perCall.map (fun s => decide (setBound p s))).getD true = true

instance (p : Profile) (g : Grant) : Decidable (grantBound p g) := by
  unfold grantBound
  infer_instance

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9:
  9.  Auth Token Extensions

     R3 extends the auth token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-auth+jwt) with
     claims for audit provenance and vocabulary-based grants.  The
     resource can enforce authorization directly from these claims.

     The base claims are those of Auth Token Structure in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) and are not restated here.  The
     issuer is the AS in four-party access and the PS in three-party
     access Section 8.  An auth token carries no agent identifier; cnf
     binds it to one key, and the resource enforces against sub and the R3
     claims below.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI of the R3
     document that was in effect at approval time. - *r3_s256* (REQUIRED
     for R3): The SHA-256 hash of that R3 document. - *r3_granted*
     (REQUIRED for R3): Operations the issuer fully authorized.  The
     resource serves these immediately. - *r3_per_call* (OPTIONAL):
     Operations authorized in principle but requiring per-call approval
     based on the specific parameters the agent provides.

     {
       "typ": "aa-auth+jwt",
       "alg": "Ed25519",
       "kid": "as-key-1"
     }

     {
       "iss": "https://as.example.com",
       "dwk": "aauth-access.json",
       "aud": "https://calendar.example.com",
       "jti": "at-9d4c1e",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "r3_granted": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "list_calendar_events" },
           { "tool": "modify_calendar_event" }
         ]
       },
       "r3_per_call": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "create_calendar_event" }
         ]
       },
       "iat": 1741824000,
       "exp": 1741824900
     }

     *r3_uri* and *r3_s256* provide audit provenance: a permanent,
     verifiable record of which R3 document was in effect at approval
     time.  The issuer can verify the R3 document by fetching r3_uri and
     checking r3_s256.

     *r3_granted* and *r3_per_call* use the same vocabulary-specific
     operation format as the R3 document's operations field and the
     agent's r3_operations request:

     *  *vocabulary* (REQUIRED).  The vocabulary URI.
     *  *operations* (REQUIRED).  An array of operations using the
        vocabulary-specific structure.  The issuer MAY narrow the grant to
        fewer operations than defined in the R3 document.

     The distinction: r3_granted operations are fully authorized and the
     resource serves them. r3_per_call operations require the resource to
     challenge when the agent actually calls.  On the challenge the
     resource builds a *per-call proposal* Section 10 — a content-
     addressed document carrying the specific parameters of the call — and
     the issuer evaluates those concrete parameters before issuing a per-
     call auth token.

draft-hardt-aauth-r3-00 9.1:
  9.1.  Resource Enforcement

     The resource matches each incoming API call against the auth token
     claims:

     1.  *Match in r3_granted*: serve the request.
     2.  *Match in r3_per_call*: build a per-call proposal Section 10 and
         return AAuth-Requirement with a resource token referencing it.
         The issuer evaluates the specific call against the proposed
         parameters.
     3.  *No match*: reject the request.

     No token introspection or R3 document fetch is needed at enforcement
     time.  The resource uses the vocabulary it already understands.

     When r3_operations was not used (the agent received the resource
     token in a challenge rather than from the authorization endpoint),
     the issuer populates r3_granted and r3_per_call based on the
     operations defined in the R3 document and its own policy.  The issuer
     decides which operations to grant outright and which to make per-
     call.

draft-hardt-aauth-r3-00 11.5:
  11.5.  Operation Access Annotations Are Not Authorization

     An operation access annotation Section 5 is published in a document
     any agent can fetch, and it is a statement of expectation, not a
     grant.  A resource MUST NOT treat the presence of an annotation as
     evidence of anything about the caller, and MUST enforce every request
     against the credential actually presented and the claims it carries.
     An agent that has read an annotation has learned only what the
     resource expects to ask for.

     The converse also holds.  Annotations reveal which of a resource's
     operations are gated and which are metered.  That is the information
     the mechanism exists to publish, and a resource unwilling to disclose
     its authorization posture per operation omits the annotations and
     challenges at runtime instead.

draft-hardt-aauth-r3-00 11.6:
  11.6.  Grant Enforcement

     Resources MUST enforce r3_granted and r3_per_call claims in auth
     tokens.  Operations in r3_granted define fully authorized access.
     Operations in r3_per_call MUST trigger an AAuth-Requirement before
     being served.  The resource MUST reject API calls that do not match
     an operation in either claim.
-/
def approvedOperation (g : Grant) (op : Operation) : Prop := g.granted.matches op
/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9:
  9.  Auth Token Extensions

     R3 extends the auth token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-auth+jwt) with
     claims for audit provenance and vocabulary-based grants.  The
     resource can enforce authorization directly from these claims.

     The base claims are those of Auth Token Structure in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) and are not restated here.  The
     issuer is the AS in four-party access and the PS in three-party
     access Section 8.  An auth token carries no agent identifier; cnf
     binds it to one key, and the resource enforces against sub and the R3
     claims below.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI of the R3
     document that was in effect at approval time. - *r3_s256* (REQUIRED
     for R3): The SHA-256 hash of that R3 document. - *r3_granted*
     (REQUIRED for R3): Operations the issuer fully authorized.  The
     resource serves these immediately. - *r3_per_call* (OPTIONAL):
     Operations authorized in principle but requiring per-call approval
     based on the specific parameters the agent provides.

     {
       "typ": "aa-auth+jwt",
       "alg": "Ed25519",
       "kid": "as-key-1"
     }

     {
       "iss": "https://as.example.com",
       "dwk": "aauth-access.json",
       "aud": "https://calendar.example.com",
       "jti": "at-9d4c1e",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "r3_granted": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "list_calendar_events" },
           { "tool": "modify_calendar_event" }
         ]
       },
       "r3_per_call": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "create_calendar_event" }
         ]
       },
       "iat": 1741824000,
       "exp": 1741824900
     }

     *r3_uri* and *r3_s256* provide audit provenance: a permanent,
     verifiable record of which R3 document was in effect at approval
     time.  The issuer can verify the R3 document by fetching r3_uri and
     checking r3_s256.

     *r3_granted* and *r3_per_call* use the same vocabulary-specific
     operation format as the R3 document's operations field and the
     agent's r3_operations request:

     *  *vocabulary* (REQUIRED).  The vocabulary URI.
     *  *operations* (REQUIRED).  An array of operations using the
        vocabulary-specific structure.  The issuer MAY narrow the grant to
        fewer operations than defined in the R3 document.

     The distinction: r3_granted operations are fully authorized and the
     resource serves them. r3_per_call operations require the resource to
     challenge when the agent actually calls.  On the challenge the
     resource builds a *per-call proposal* Section 10 — a content-
     addressed document carrying the specific parameters of the call — and
     the issuer evaluates those concrete parameters before issuing a per-
     call auth token.

draft-hardt-aauth-r3-00 9.1:
  9.1.  Resource Enforcement

     The resource matches each incoming API call against the auth token
     claims:

     1.  *Match in r3_granted*: serve the request.
     2.  *Match in r3_per_call*: build a per-call proposal Section 10 and
         return AAuth-Requirement with a resource token referencing it.
         The issuer evaluates the specific call against the proposed
         parameters.
     3.  *No match*: reject the request.

     No token introspection or R3 document fetch is needed at enforcement
     time.  The resource uses the vocabulary it already understands.

     When r3_operations was not used (the agent received the resource
     token in a challenge rather than from the authorization endpoint),
     the issuer populates r3_granted and r3_per_call based on the
     operations defined in the R3 document and its own policy.  The issuer
     decides which operations to grant outright and which to make per-
     call.

draft-hardt-aauth-r3-00 11.5:
  11.5.  Operation Access Annotations Are Not Authorization

     An operation access annotation Section 5 is published in a document
     any agent can fetch, and it is a statement of expectation, not a
     grant.  A resource MUST NOT treat the presence of an annotation as
     evidence of anything about the caller, and MUST enforce every request
     against the credential actually presented and the claims it carries.
     An agent that has read an annotation has learned only what the
     resource expects to ask for.

     The converse also holds.  Annotations reveal which of a resource's
     operations are gated and which are metered.  That is the information
     the mechanism exists to publish, and a resource unwilling to disclose
     its authorization posture per operation omits the annotations and
     challenges at runtime instead.

draft-hardt-aauth-r3-00 11.6:
  11.6.  Grant Enforcement

     Resources MUST enforce r3_granted and r3_per_call claims in auth
     tokens.  Operations in r3_granted define fully authorized access.
     Operations in r3_per_call MUST trigger an AAuth-Requirement before
     being served.  The resource MUST reject API calls that do not match
     an operation in either claim.
-/
def perCallOperation (g : Grant) (op : Operation) : Prop :=
  (g.perCall.map (fun s => decide (s.matches op))).getD false = true

instance (g : Grant) (op : Operation) : Decidable (approvedOperation g op) := by
  unfold approvedOperation
  infer_instance

instance (g : Grant) (op : Operation) : Decidable (perCallOperation g op) := by
  unfold perCallOperation
  infer_instance

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 9:
  9.  Auth Token Extensions

     R3 extends the auth token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-auth+jwt) with
     claims for audit provenance and vocabulary-based grants.  The
     resource can enforce authorization directly from these claims.

     The base claims are those of Auth Token Structure in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) and are not restated here.  The
     issuer is the AS in four-party access and the PS in three-party
     access Section 8.  An auth token carries no agent identifier; cnf
     binds it to one key, and the resource enforces against sub and the R3
     claims below.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI of the R3
     document that was in effect at approval time. - *r3_s256* (REQUIRED
     for R3): The SHA-256 hash of that R3 document. - *r3_granted*
     (REQUIRED for R3): Operations the issuer fully authorized.  The
     resource serves these immediately. - *r3_per_call* (OPTIONAL):
     Operations authorized in principle but requiring per-call approval
     based on the specific parameters the agent provides.

     {
       "typ": "aa-auth+jwt",
       "alg": "Ed25519",
       "kid": "as-key-1"
     }

     {
       "iss": "https://as.example.com",
       "dwk": "aauth-access.json",
       "aud": "https://calendar.example.com",
       "jti": "at-9d4c1e",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "r3_granted": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "list_calendar_events" },
           { "tool": "modify_calendar_event" }
         ]
       },
       "r3_per_call": {
         "vocabulary": "urn:aauth:vocabulary:mcp",
         "operations": [
           { "tool": "create_calendar_event" }
         ]
       },
       "iat": 1741824000,
       "exp": 1741824900
     }

     *r3_uri* and *r3_s256* provide audit provenance: a permanent,
     verifiable record of which R3 document was in effect at approval
     time.  The issuer can verify the R3 document by fetching r3_uri and
     checking r3_s256.

     *r3_granted* and *r3_per_call* use the same vocabulary-specific
     operation format as the R3 document's operations field and the
     agent's r3_operations request:

     *  *vocabulary* (REQUIRED).  The vocabulary URI.
     *  *operations* (REQUIRED).  An array of operations using the
        vocabulary-specific structure.  The issuer MAY narrow the grant to
        fewer operations than defined in the R3 document.

     The distinction: r3_granted operations are fully authorized and the
     resource serves them. r3_per_call operations require the resource to
     challenge when the agent actually calls.  On the challenge the
     resource builds a *per-call proposal* Section 10 — a content-
     addressed document carrying the specific parameters of the call — and
     the issuer evaluates those concrete parameters before issuing a per-
     call auth token.

draft-hardt-aauth-r3-00 9.1:
  9.1.  Resource Enforcement

     The resource matches each incoming API call against the auth token
     claims:

     1.  *Match in r3_granted*: serve the request.
     2.  *Match in r3_per_call*: build a per-call proposal Section 10 and
         return AAuth-Requirement with a resource token referencing it.
         The issuer evaluates the specific call against the proposed
         parameters.
     3.  *No match*: reject the request.

     No token introspection or R3 document fetch is needed at enforcement
     time.  The resource uses the vocabulary it already understands.

     When r3_operations was not used (the agent received the resource
     token in a challenge rather than from the authorization endpoint),
     the issuer populates r3_granted and r3_per_call based on the
     operations defined in the R3 document and its own policy.  The issuer
     decides which operations to grant outright and which to make per-
     call.
-/
def narrows (granted source : OperationSet) : Bool :=
  granted.vocabulary == source.vocabulary && granted.operations.all source.operations.contains

end AAuth
