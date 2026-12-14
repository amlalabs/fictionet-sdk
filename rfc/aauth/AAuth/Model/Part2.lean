module

public import AAuth.Model.Part1

@[expose] public section

namespace AAuth

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.2:
  7.1.2.  Person Token Structure

     A person token is a JWT with typ: aa-person+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: PS URL
     *  dwk: aauth-person.json
     *  cnf: jwk is the agent's public key
     *  exp: Person tokens MUST NOT have a lifetime exceeding 1 hour, and
        MUST NOT outlive the agent token presented when the token was
        requested, the upstream_token when the request carried one
        Section 10.1.1, or, when mission_s256 is present, the mission's
        expires_at Section 8.2.

     Required payload claims specific to person tokens:

     *  aud: The URL of the resource this token identifies the person to
     *  sub: Directed user identifier, with the same value the PS uses in
        the sub claim of auth tokens it issues for this aud Section 9.4.1

     Optional payload claims:

     *  mission_s256: The mission the agent is operating under Section 8,
        when the request named one.  The base64url-encoded SHA-256 hash of
        the approved mission JSON, without padding.
     *  tenant: Tenant identifier per OpenID Connect Enterprise Extensions
        1.0 [OpenID.Enterprise], declaring the organization the person
        belongs to.  It lets a resource apply organizational policy before
        it issues anything Section 13.10.  It is not part of the
        identifier; see Section 14.1.

     {
       "typ": "aa-person+jwt",
       "alg": "Ed25519",
       "kid": "ps-key-1"
     }

     {
       "iss": "https://ps.example",
       "dwk": "aauth-person.json",
       "aud": "https://resource.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "jti": "pt-3ab910",
       "iat": 1730217600,
       "exp": 1730221200
     }

     A person token MUST NOT contain scope or account.

draft-hardt-oauth-aauth-protocol-11 14.1:
  14.1.  Directed Identifiers

     The PS SHOULD provide a pairwise pseudonymous user identifier (sub)
     per resource, preventing resources from correlating users across
     trust domains.  Each resource sees a different sub for the same user,
     preserving user privacy.

     A sub MUST be unique within the issuer, so (iss, sub) identifies the
     person unambiguously and tenant is never part of the identifier.  The
     same value MUST be used in the person token Section 7.1.2, in the
     resource token the resource derives from it, and in every auth token
     issued for that resource, and MUST NOT vary with the agent or its
     key.

     Directed identifiers limit correlation between resources.  They do
     not make a person's activity at one resource unlinkable across their
     agents: the agent signs with one key everywhere and that key appears
     in cnf in every token, so parties able to compare thumbprints
     correlate regardless of sub.

     The person token reduces what a resource learns before authorization
     rather than increasing it.  Presenting an agent token discloses the
     agent provider's domain and an agent identifier that is the same at
     every resource the agent visits — and because each agent belongs to
     exactly one person Section 13.14, that identifier is a globally
     correlatable pseudonym for the person.  A person token replaces both
     with an identifier scoped to the one resource receiving it.
-/
structure Identity where
  ps : Name
  sub : Name
  mission : Option Name := none
  tenant : Option Name := none
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 4.2.4:
  4.2.4.  PS Authorization Access (Three-Party)

     The resource has no access server.  It accepts identity and consent
     asserted by whichever PS issued the person token it verified, and
     applies its own policy to the claims in the auth token the PS returns
     Section 13.7.  Any PS can assert to any resource without bilateral
     setup.

     Agent                                 Resource       PS
       |                                      |            |
       | HTTP Sig w/ person_token             |            |
       | POST authorization_endpoint          |            |
       |------------------------------------->|            |
       |                                      |            |
       | resource_token (aud = PS URL)        |            |
       |<-------------------------------------|            |
       |                                      |            |
       | HTTP Sig w/ agent_token              |            |
       | POST auth_token_endpoint             |            |
       | w/ resource_token                    |            |
       | + presented_token                    |            |
       |-------------------------------------------------->|
       |                                      |            |
       | auth_token                           |            |
       |<--------------------------------------------------|
       |                                      |            |
       | HTTP Sig w/ auth_token               |            |
       | GET /api/documents                   |            |
       |------------------------------------->|            |
       |                                      |            |
       | 200 OK                               |            |
       |<-------------------------------------|            |

                Figure 5: PS Authorization Access (Three-Party)

     1.  Presenting its person token, the agent requests access at the
         resource's authorization endpoint, or calls the resource and
         receives a 401 challenge carrying a resource token Section 6.
     2.  The agent sends the resource token to its PS, which returns an
         auth token Section 7.2.
     3.  The agent presents the auth token to the resource.

draft-hardt-oauth-aauth-protocol-11 7.1.4:
  7.1.4.  Person Token Verification

     Verify the person token per Section 11.5.2, with typ aa-person+jwt
     and dwk aauth-person.json, then:

     1.  Verify aud matches the resource's own identifier.

     2.  cnf.jwk is REQUIRED.  Verify it matches the key used to sign the
         HTTP request, applying the same structural checks as auth token
         verification Section 9.4.3.2.

     A recipient MUST reject an aa-person+jwt wherever an auth token is
     required.  Only typ distinguishes the two Section 13.11.

     sub is unique within the issuer, not globally.  A resource MUST treat
     (iss, sub) as the identifier, MUST treat the value as opaque, and
     MUST NOT match a sub received from one issuer against a record
     established under another, however the values compare.
-/
structure Subject where
  issuer : Name
  sub : Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.4:
  7.1.4.  Person Token Verification

     Verify the person token per Section 11.5.2, with typ aa-person+jwt
     and dwk aauth-person.json, then:

     1.  Verify aud matches the resource's own identifier.

     2.  cnf.jwk is REQUIRED.  Verify it matches the key used to sign the
         HTTP request, applying the same structural checks as auth token
         verification Section 9.4.3.2.

     A recipient MUST reject an aa-person+jwt wherever an auth token is
     required.  Only typ distinguishes the two Section 13.11.

     sub is unique within the issuer, not globally.  A resource MUST treat
     (iss, sub) as the identifier, MUST treat the value as opaque, and
     MUST NOT match a sub received from one issuer against a record
     established under another, however the values compare.
-/
def Identity.subject (identity : Identity) : Subject := ⟨identity.ps, identity.sub⟩

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12:
  11.12.  Token Revocation

     A PS and an AS SHOULD provide a revocation endpoint, and so SHOULD a
     resource that accepts person tokens.  A resource that accepts only
     agent tokens receives no revocations.  Revocation endpoints are
     advertised in server metadata as revocation_endpoint.  A server
     without one honors a revoked token until its exp.

draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
structure TokenRef where
  issuer : Name
  jti : Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.12.1:
  11.12.1.  Revocation Request

     The endpoint accepts a signed POST.  The caller signs as a server
     Section 11.3.2, and recipients MUST verify the caller's identity via
     HTTP Message Signatures.  The signature MUST cover content-digest and
     content-type along with the base components Section 11.3.3.1, at a
     resource's revocation endpoint as much as a PS's or an AS's.

     POST /revoke HTTP/1.1
     Host: resource.example
     Content-Type: application/json
     Signature-Key: sig=jwks_uri;id="https://ps.example";
         dwk="aauth-person.json";kid="key-1"

     {
       "jti": "unique-token-identifier",
       "exp": 1788727813
     }

     *  jti (REQUIRED): The token to revoke, within the caller's
        namespace.
     *  exp (REQUIRED): The revoked token's own expiration, which bounds
        how long the recipient has to remember the revocation.

     The issuer is not a request parameter.  The recipient takes it from
     the identity it verified on the signature: a caller revokes only its
     own tokens.  Recipients maintaining revocation state MUST key it by
     (iss, jti), where iss is the verified identity of the caller.  A
     recipient MAY discard an entry once the current time is past exp plus
     its clock skew tolerance, and MAY reject a revocation whose exp is
     further in the future than the longest lifetime it accepts for any
     token.
-/
def Common.ref (c : Common) : TokenRef := ⟨c.iss, c.jti⟩

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 7.1.2:
  7.1.2.  Person Token Structure

     A person token is a JWT with typ: aa-person+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: PS URL
     *  dwk: aauth-person.json
     *  cnf: jwk is the agent's public key
     *  exp: Person tokens MUST NOT have a lifetime exceeding 1 hour, and
        MUST NOT outlive the agent token presented when the token was
        requested, the upstream_token when the request carried one
        Section 10.1.1, or, when mission_s256 is present, the mission's
        expires_at Section 8.2.

     Required payload claims specific to person tokens:

     *  aud: The URL of the resource this token identifies the person to
     *  sub: Directed user identifier, with the same value the PS uses in
        the sub claim of auth tokens it issues for this aud Section 9.4.1

     Optional payload claims:

     *  mission_s256: The mission the agent is operating under Section 8,
        when the request named one.  The base64url-encoded SHA-256 hash of
        the approved mission JSON, without padding.
     *  tenant: Tenant identifier per OpenID Connect Enterprise Extensions
        1.0 [OpenID.Enterprise], declaring the organization the person
        belongs to.  It lets a resource apply organizational policy before
        it issues anything Section 13.10.  It is not part of the
        identifier; see Section 14.1.

     {
       "typ": "aa-person+jwt",
       "alg": "Ed25519",
       "kid": "ps-key-1"
     }

     {
       "iss": "https://ps.example",
       "dwk": "aauth-person.json",
       "aud": "https://resource.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "cnf": { "jwk": { "kty": "OKP", "crv": "Ed25519",
                         "x": "NzbLsXh8uDCcd...", "alg": "Ed25519" } },
       "mission_s256": "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk",
       "jti": "pt-3ab910",
       "iat": 1730217600,
       "exp": 1730221200
     }

     A person token MUST NOT contain scope or account.

draft-hardt-oauth-aauth-protocol-11 9.4.1:
  9.4.1.  Auth Token Structure

     An auth token is a JWT with typ: aa-auth+jwt.  Its header and the
     claims iss, dwk, jti, iat, exp, and cnf are as defined in
     Section 11.5.1, with:

     *  iss: The URL of the server that issued the auth token — an AS
        (four-party) or a PS (three-party)
     *  dwk: aauth-access.json when issued by an AS, aauth-person.json
        when issued by a PS
     *  cnf: jwk is the agent's public key
     *  exp: Auth tokens MUST NOT have a lifetime exceeding 1 hour, MUST
        NOT expire later than the agent token used to obtain them
        Section 7.9, and MUST NOT expire later than the presented_token of
        the token request Section 7.2 and Section 9.1.1 — a person token,
        which the PS capped at the mission's expires_at when mission_s256
        is present Section 7.1.2, or an auth token bounded the same way in
        its turn.  When the token request carried upstream_token
        Section 10.1.1, the auth token MUST NOT expire later than that
        token either.  A PS-issued auth token carrying mission_s256 MUST
        NOT expire later than the mission's expires_at Section 8.2.

     Required payload claims specific to auth tokens: - aud: The URL of
     the resource the agent is authorized to access. - ps: The person
     server the person is represented by.  Equal to iss when a PS issued
     the token.  An intermediary acting as an agent routes its downstream
     token request here Section 10.1.1. - sub: Directed user identifier,
     copied from the resource token.  An opaque string, unique within iss,
     that identifies the person.  The PS SHOULD derive a pairwise
     pseudonymous value per resource (aud), so different resources see
     different values for the same person Section 14.1.  An auth token
     carries no agent identifier and no delegation chain. cnf binds it to
     one key, and the resource enforces against sub and scope.

     Optional payload claims: - scope: Authorized scopes, as a space-
     separated string of scope values consistent with [RFC9068]
     Section 2.2.3 - account: The account the authorization is for, copied
     from the resource token Section 11.11. - mission_s256: Copied from
     the resource token when it carried one.  Present when the auth token
     was issued in the context of a mission. - tenant: Tenant identifier
     per OpenID Connect Enterprise Extensions 1.0 [OpenID.Enterprise],
     declaring the organization the person belongs to. (iss, tenant)
     identifies the organization.  It is not part of the person's
     identifier, which is (iss, sub).

     The auth token MAY include additional claims registered in the IANA
     JSON Web Token Claims Registry [RFC7519] or defined in OpenID Connect
     Core 1.0 [OpenID.Core] Section 5.1.
-/
structure Bound where
  aud : Name
  key : Key
  identity : Identity
  deriving DecidableEq, Repr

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

draft-hardt-aauth-r3-00 11.2:
  11.2.  Hash Verification

     A party that fetches an R3 document MUST verify r3_s256 against it
     before using it.  Failure to verify allows a resource to serve
     different content than what was hashed in the resource token.

draft-hardt-aauth-r3-00 7.3:
  7.3.  Resource Token Extensions

     R3 extends the resource token defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol]) (a JWT with typ: aa-resource+jwt)
     with two additional payload claims.  When a resource includes R3
     information, it MUST include both.

     The base claims are those of Resource Token Structure in AAuth
     Protocol ([I-D.hardt-oauth-aauth-protocol]) and are not restated
     here.  Note that aud is the PS URL in three-party access and the AS
     URL in four-party access, and that on a per-call challenge
     presented_jti names the auth token the request carried.

     R3 extension claims: - *r3_uri* (REQUIRED for R3): The URI where the
     AS and the PS fetch the R3 document, with a signed request
     Section 11.1. - *r3_s256* (REQUIRED for R3): The SHA-256 hash of the
     R3 document at r3_uri, base64url-encoded without padding.

     {
       "typ": "aa-resource+jwt",
       "alg": "Ed25519",
       "kid": "resource-key-1"
     }

     {
       "iss": "https://calendar.example.com",
       "dwk": "aauth-resource.json",
       "aud": "https://as.example.com",
       "jti": "rt-8f3a2b",
       "ps": "https://ps.example",
       "sub": "8f14e45fceea167a5a36dedd4bea2543",
       "presented_jti": "pt-3ab910",
       "agent_jkt": "NzbLsXh8uDCcd-6MNwXF4W_7noWXFZAfHkxZsRGC9Xs",
       "r3_uri": "https://calendar.example.com/r3/a1b2c3d4",
       "r3_s256": "aBcDeFgHiJkLmNoPqRsTuVwXyZ0123456789abcd",
       "iat": 1741824000,
       "exp": 1741824300
     }

     Resource tokens MAY include both scope (as defined in AAuth Protocol
     ([I-D.hardt-oauth-aauth-protocol])) and R3 claims.  When both are
     present, the auth token's issuer MUST enforce both independently.
-/
structure R3Ref where
  uri : Name
  digest : Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 4.2:
  4.2.  Operation Identifier Scope

     Operation identifiers are scoped to the discovery endpoint the
     resource advertises for that vocabulary in r3_vocabularies.  A
     resource advertises exactly one discovery endpoint per vocabulary,
     and each underlying format requires operation identifiers to be
     unique within a single definition (OpenAPI operationId within a
     document, MCP tool names within a server, GraphQL operation names
     within a schema, AsyncAPI operationId within a document).  Bare
     identifiers in r3_operations requests, R3 documents, and r3_granted/
     r3_per_call claims therefore resolve unambiguously against that one
     definition, and no additional qualifier appears in tokens.

     A resource that aggregates multiple backend services behind a single
     resource identifier MUST do one of the following: present them as one
     valid definition at the discovery endpoint (renaming colliding
     identifiers as needed to satisfy the format's uniqueness rules), or
     expose the services under separate resource identifiers (in which
     case the auth token's aud claim distinguishes them).  Identical
     identifiers at _different_ resources are already disambiguated by
     token binding: an auth token is bound to one resource via aud, and
     r3_uri/r3_s256 pin the exact R3 document the grant was drawn from.

draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.
-/
structure Operation where
  vocabulary : Name
  id : Name
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-aauth-r3-00 7.1:
  7.1.  Fields

     *vocabulary* (REQUIRED).  The vocabulary URI identifying how
     operations are expressed.  MUST match one of the vocabularies the
     resource advertises in r3_vocabularies.

     *operations* (REQUIRED).  An array of operations covered by this R3
     document, using the vocabulary-specific structure defined in
     Section 4.3.1 through Section 4.3.7.  This is the same format used in
     the agent's r3_operations request and in the auth token's r3_granted
     and r3_per_call claims.

     *account* (OPTIONAL).  Present when the authorization endpoint
     request carried an account parameter
     ([I-D.hardt-oauth-aauth-protocol], Account Binding), carrying that
     same value.  It identifies which account at the resource this
     authorization covers.

     When account is present, the display section SHOULD name the account
     in terms the person recognises.  The value itself is an identifier in
     the resource's namespace and may be opaque — a numeric company id, a
     workspace key — so a consent screen rendering it verbatim tells the
     person nothing about which of their accounts is being authorized.
     The resource holds the human-readable name and display is where it
     belongs; a PS renders display and is not expected to interpret
     account.

     *display* (RECOMMENDED).  Human-readable descriptions of the
     consequences of granting this access.  The resource describes what
     _it_ does, not what the agent intends:

     *  summary (REQUIRED if display present).  A short plain-language
        description suitable for a consent screen.
     *  implications (OPTIONAL).  Side effects of granting this access:
        emails sent, records modified, costs incurred.
     *  data_accessed (OPTIONAL).  What data becomes visible to the
        caller.
     *  irreversible (OPTIONAL).  Plain-language description of actions
        that cannot be undone.
-/
structure OperationSet where
  vocabulary : Name
  operations : List Name
  deriving DecidableEq, Repr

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
def OperationSet.matches (s : OperationSet) (op : Operation) : Prop :=
  op.vocabulary = s.vocabulary ∧ op.id ∈ s.operations

instance (s : OperationSet) (op : Operation) : Decidable (s.matches op) := by
  unfold OperationSet.matches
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
-/
structure Grant where
  reference : R3Ref
  granted : OperationSet
  perCall : Option OperationSet
  deriving DecidableEq, Repr


end AAuth
