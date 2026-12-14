module

public import AAuth.Branches.Part2

@[expose] public section

namespace AAuth.Branches

open Identifiers

/-! ## Metadata documents (§11.2) and JWKS (§11.4) -/

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2:
  11.2.  Metadata Documents

     Participants publish metadata at well-known URLs ([RFC8615]).

     When fetching a metadata document, implementations MUST verify that
     it contains an issuer member, and that the issuer value matches the
     URL the document was retrieved from (the URL minus the /.well-
     known/{dwk} suffix), compared by byte equality.  A document with no
     issuer MUST be rejected with issuer_missing; one whose issuer does
     not match MUST be rejected with issuer_mismatch
     ([I-D.hardt-httpbis-signature-key]).  This is the check [RFC8414],
     Section 3.3 requires of authorization server metadata, and it
     prevents a document hosted at one domain from claiming the issuer of
     another.

     The following fields are defined identically across all four metadata
     documents (aauth-agent.json, aauth-resource.json, aauth-person.json,
     aauth-access.json):

     +=====================+===========+====================================+
     |Field                |Requirement|Description                         |
     +=====================+===========+====================================+
     |issuer               |REQUIRED   |The server's HTTPS URL.  MUST match |
     |                     |           |the URL the document was fetched    |
     |                     |           |from.  Placed in the iss claim of   |
     |                     |           |JWTs issued by this server.         |
     +---------------------+-----------+------------------------------------+
     |jwks_uri             |REQUIRED   |URL to the server's JSON Web Key    |
     |                     |(see per-  |Set.                                |
     |                     |role)      |                                    |
     +---------------------+-----------+------------------------------------+
     |accept_signature_algs|OPTIONAL   |JSON array of fully-specified JWS   |
     |                     |           |algorithm identifiers the server's  |
     |                     |           |verifier accepts, exactly the set.  |
     |                     |           |Same semantics as the Accept-       |
     |                     |           |Signature-Alg response header       |
     |                     |           |([I-D.hardt-httpbis-signature-key]).|
     |                     |           |One list per server, covering every |
     |                     |           |endpoint.  A server MAY omit it.    |
     +---------------------+-----------+------------------------------------+
     |name                 |OPTIONAL   |Human-readable display name.        |
     +---------------------+-----------+------------------------------------+
     |description          |OPTIONAL   |Markdown string describing the      |
     |                     |           |server, for display at consent      |
     |                     |           |screens or dashboards.              |
     |                     |           |Implementations MUST sanitize before|
     |                     |           |rendering.                          |
     +---------------------+-----------+------------------------------------+
     |logo_uri             |OPTIONAL   |URL to the server's logo.  MUST use |
     |                     |           |https.                              |
     +---------------------+-----------+------------------------------------+
     |logo_dark_uri        |OPTIONAL   |URL to the server's logo for dark   |
     |                     |           |backgrounds.  MUST use https.       |
     +---------------------+-----------+------------------------------------+
     |documentation_uri    |OPTIONAL   |URL with developer documentation.   |
     |                     |           |MUST use https.                     |
     +---------------------+-----------+------------------------------------+
     |tos_uri              |OPTIONAL   |URL to terms of service.  MUST use  |
     |                     |           |https.                              |
     +---------------------+-----------+------------------------------------+
     |policy_uri           |OPTIONAL   |URL to privacy policy.  MUST use    |
     |                     |           |https.                              |
     +---------------------+-----------+------------------------------------+

                                    Table 12

     AAuth uses issuer rather than the resource field of RFC 9728, and
     unprefixed field names rather than RFC 9728's resource_-prefixed
     forms Appendix C.2.3.

     The per-role sections below list role-specific fields and role-
     specific requirement differences.
-/
/-- §11.2: "implementations MUST verify that it contains an issuer member, and
that the issuer value matches the URL the document was retrieved from (the URL
minus the /.well-known/{dwk} suffix), compared by byte equality"; otherwise
`issuer_missing` or `issuer_mismatch`. -/
inductive MetadataCheck where
  | ok
  | issuerMissing
  | issuerMismatch
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2:
  11.2.  Metadata Documents

     Participants publish metadata at well-known URLs ([RFC8615]).

     When fetching a metadata document, implementations MUST verify that
     it contains an issuer member, and that the issuer value matches the
     URL the document was retrieved from (the URL minus the /.well-
     known/{dwk} suffix), compared by byte equality.  A document with no
     issuer MUST be rejected with issuer_missing; one whose issuer does
     not match MUST be rejected with issuer_mismatch
     ([I-D.hardt-httpbis-signature-key]).  This is the check [RFC8414],
     Section 3.3 requires of authorization server metadata, and it
     prevents a document hosted at one domain from claiming the issuer of
     another.

     The following fields are defined identically across all four metadata
     documents (aauth-agent.json, aauth-resource.json, aauth-person.json,
     aauth-access.json):

     +=====================+===========+====================================+
     |Field                |Requirement|Description                         |
     +=====================+===========+====================================+
     |issuer               |REQUIRED   |The server's HTTPS URL.  MUST match |
-/
def metadataCheck (fetchedFrom : Text) (issuer : Option Text) : MetadataCheck :=
  match issuer with
  | none => .issuerMissing
  | some i => if i = fetchedFrom then .ok else .issuerMismatch

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2.1:
  11.2.1.  Agent Provider Metadata

     Published at /.well-known/aauth-agent.json:

     {
       "issuer": "https://agent.example",
       "jwks_uri": "https://agent.example/.well-known/jwks.json",
       "name": "Example AI Assistant",
       "description": "**Example AI Assistant** drafts and sends email on your behalf.",
       "logo_uri": "https://agent.example/logo.png",
       "logo_dark_uri": "https://agent.example/logo-dark.png",
       "documentation_uri": "https://agent.example/docs",
       "callback_endpoint": "https://agent.example/callback",
       "event_endpoint": "https://agent.example/events",
       "localhost_callback_allowed": true,
       "tos_uri": "https://agent.example/tos",
       "policy_uri": "https://agent.example/privacy"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The agent provider's HTTPS URL (the domain in
        agent identifiers it issues).  Placed in the iss claim of agent
        tokens.
     *  jwks_uri (REQUIRED): URL to the agent provider's JSON Web Key Set.
     *  callback_endpoint (OPTIONAL): The agent's HTTPS callback endpoint
        URL Section 7.3.
     *  event_endpoint (OPTIONAL): HTTPS URL at which the AP receives
        event tokens from resources.  Required if the AP supports AAuth
        Events ([I-D.hardt-aauth-events]).
     *  localhost_callback_allowed (OPTIONAL): Boolean.  Default: false.
-/
/-- §§11.2.1 to 11.2.4: the REQUIRED members of each metadata document. -/
inductive Role where
  | agentProvider | personServer | accessServer | resource
  deriving DecidableEq, Repr

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2.1:
  11.2.1.  Agent Provider Metadata

     Published at /.well-known/aauth-agent.json:

     {
       "issuer": "https://agent.example",
       "jwks_uri": "https://agent.example/.well-known/jwks.json",
       "name": "Example AI Assistant",
       "description": "**Example AI Assistant** drafts and sends email on your behalf.",
       "logo_uri": "https://agent.example/logo.png",
       "logo_dark_uri": "https://agent.example/logo-dark.png",
       "documentation_uri": "https://agent.example/docs",
       "callback_endpoint": "https://agent.example/callback",
       "event_endpoint": "https://agent.example/events",
       "localhost_callback_allowed": true,
       "tos_uri": "https://agent.example/tos",
       "policy_uri": "https://agent.example/privacy"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The agent provider's HTTPS URL (the domain in
        agent identifiers it issues).  Placed in the iss claim of agent
        tokens.
     *  jwks_uri (REQUIRED): URL to the agent provider's JSON Web Key Set.
     *  callback_endpoint (OPTIONAL): The agent's HTTPS callback endpoint
        URL Section 7.3.
     *  event_endpoint (OPTIONAL): HTTPS URL at which the AP receives
        event tokens from resources.  Required if the AP supports AAuth
        Events ([I-D.hardt-aauth-events]).
     *  localhost_callback_allowed (OPTIONAL): Boolean.  Default: false.

draft-hardt-oauth-aauth-protocol-11 11.2.2:
  11.2.2.  Person Server Metadata

     Published at /.well-known/aauth-person.json:

     {
       "issuer": "https://ps.example",
       "name": "Example Person Server",
       "description": "**Example Person Server** — manage which agents act for you and review what they do.",
       "logo_uri": "https://ps.example/logo.png",
       "logo_dark_uri": "https://ps.example/logo-dark.png",
       "documentation_uri": "https://ps.example/docs",
       "tos_uri": "https://ps.example/tos",
       "policy_uri": "https://ps.example/privacy",
       "auth_token_endpoint": "https://ps.example/token",
       "person_token_endpoint": "https://ps.example/person",
       "mission_endpoint": "https://ps.example/mission",
       "permission_endpoint": "https://ps.example/permission",
       "audit_endpoint": "https://ps.example/audit",
       "interaction_endpoint": "https://ps.example/interaction",
       "mission_control_endpoint": "https://ps.example/mission-control",
       "jwks_uri": "https://ps.example/.well-known/jwks.json"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The PS's HTTPS URL.  Placed in the iss claim of
        JWTs issued by the PS.
     *  jwks_uri (REQUIRED): URL to the PS's JSON Web Key Set.
     *  auth_token_endpoint (REQUIRED): URL where agents send token
        requests Section 7.2.
     *  person_token_endpoint (REQUIRED): URL where agents request a
        person token for a resource Section 7.1.
     *  mission_endpoint (OPTIONAL): URL where an agent proposes, updates,
        and completes the missions it owns Section 8.  A mission's own URL
        is {mission_endpoint}/{mission_s256}.
     *  permission_endpoint (OPTIONAL): URL where agents request
        permission for actions not governed by a remote resource
        Section 7.7.
     *  audit_endpoint (OPTIONAL): URL where agents log actions performed
        Section 7.8.
     *  interaction_endpoint (OPTIONAL): URL where agents relay
        interactions to the user through the PS Section 7.6.
     *  mission_control_endpoint (OPTIONAL): URL of the PS's mission
        control plane, where parties other than the owning agent read and
        manage missions Section 8.6.  Its authentication model,
        operations, and responses are out of scope for this document.  A
        PS MAY also use it for a deployment's human-facing administrative
        interface. *Editor's note:* a mission control companion
        specification is TBD.
     *  revocation_endpoint (RECOMMENDED): URL where an agent provider
        revokes an agent token it issued, and where a resource revokes a
        resource token this PS holds Section 11.12.

     *  scopes_supported (RECOMMENDED): Array of scope values the PS
        supports, including identity scopes (e.g., openid, profile, email)
        and enterprise scopes (e.g., tenant, groups, roles).
     *  claims_supported (RECOMMENDED): Array of identity claim names the
        PS can provide (e.g., sub, email, name, tenant).

     The four REQUIRED fields (issuer, jwks_uri, auth_token_endpoint,
     person_token_endpoint) are the whole of what a conformant PS
     publishes.  The OPTIONAL endpoints add missions, permission checks,
     audit, and the relay channel to the person; they do not add
     conformance.

draft-hardt-oauth-aauth-protocol-11 11.2.3:
  11.2.3.  Access Server Metadata

     Published at /.well-known/aauth-access.json:

     {
       "issuer": "https://as.resource.example",
       "name": "Example Access Server",
       "description": "**Example Access Server** — issues access for the Example resource.",
       "logo_uri": "https://as.resource.example/logo.png",
       "logo_dark_uri": "https://as.resource.example/logo-dark.png",
       "documentation_uri": "https://as.resource.example/docs",
       "tos_uri": "https://as.resource.example/tos",
       "policy_uri": "https://as.resource.example/privacy",
       "auth_token_endpoint": "https://as.resource.example/token",
       "jwks_uri": "https://as.resource.example/.well-known/jwks.json"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The AS's HTTPS URL.  Placed in the iss claim of
        auth tokens.
     *  jwks_uri (REQUIRED): URL to the AS's JSON Web Key Set.
     *  auth_token_endpoint (REQUIRED): URL where PSes send token requests
        Section 9.1.
     *  revocation_endpoint (RECOMMENDED): URL where a PS revokes a person
        token it presented to this AS, and where a resource revokes a
        resource token whose aud is this AS Section 11.12.

draft-hardt-oauth-aauth-protocol-11 11.2.4:
  11.2.4.  Resource Metadata

     Published at /.well-known/aauth-resource.json.  A resource MAY
     publish this document, and SHOULD point agents at it from pages they
     reach first Section 11.2.5.  A resource that publishes none can still
     verify identity-based access and issue resource tokens and
     interaction requirements via 401 responses.

     {
       "issuer": "https://resource.example",
       "jwks_uri": "https://resource.example/.well-known/jwks.json",
       "access_mode": "auth-token",
       "name": "Example Data Service",
       "description": "**Example Data Service** stores and serves your documents.",
       "logo_uri": "https://resource.example/logo.png",
       "logo_dark_uri": "https://resource.example/logo-dark.png",
       "documentation_uri": "https://resource.example/docs",
       "tos_uri": "https://resource.example/tos",
       "policy_uri": "https://resource.example/privacy",
       "authorization_endpoint": "https://resource.example/authorize",
       "scope_descriptions": {
         "data.read": "Read access to your data and documents",
         "data.write": "Create and update your data and documents",
         "data.delete": "Permanently delete your data and documents"
       },
       "additional_signature_components": ["content-type", "content-digest"]
     }

     Role-specific fields:

     *  issuer (REQUIRED): The resource's HTTPS URL.  Placed in the iss
        claim of resource tokens.
     *  jwks_uri (REQUIRED when the resource issues resource tokens or
        makes signed calls): URL to the resource's JSON Web Key Set. A
        resource that only verifies agent signatures has no keys to
        publish and MAY omit it.
     *  access_mode (OPTIONAL): The credential flow the resource expects,
        so an agent can plan its first call.  Values defined by this
        document: agent-token (the agent signs with its agent token),
        person-token (the agent signs with a person token), session-token
        (the agent completes the resource's interaction flow and receives
        a session token via AAuth-Access), and auth-token (the agent
        obtains an auth token from its PS using a resource token; the
        initial call MUST present a person token).  Default: agent-token.
        Extensions MAY define further values, recorded in the AAuth Access
        Mode Value Registry Section 15.11; R3 ([I-D.hardt-aauth-r3])
        defines per-call.  An agent that does not recognize a value
        proceeds as with no declaration.  The declaration is advisory: a
        resource MAY return any AAuth-Requirement at runtime Section 11.6
        and MAY apply different modes to different endpoints.  An agent
        MAY use access_mode to skip resources its setup cannot satisfy,
        for example a PS-less agent and auth-token.
     *  authorization_endpoint (OPTIONAL): URL where agents request
        authorization Section 6.6.  When absent, the resource issues
        resource tokens and interaction requirements via 401 responses.

     *  scope_descriptions (OPTIONAL): Object mapping scope values to
        Markdown strings for consent display Section 11.10.
     *  signature_window (OPTIONAL): Integer.  The signature validity
        window in seconds for the created timestamp Section 11.3.4.
        Default: 60.  A resource MAY advertise a larger value for agents
        with poor clock synchronization, or a smaller one.
     *  additional_signature_components (OPTIONAL): Array of HTTP message
        component identifiers ([RFC9421]) that agents MUST include in the
        Signature-Input covered components when signing requests to this
        resource, in addition to the base components Section 11.3.3.1.
     *  revocation_endpoint (RECOMMENDED for a resource that accepts
        person tokens): URL where the issuer of an auth token or person
        token for this resource revokes it Section 11.12.  A resource that
        accepts only agent tokens receives no revocations and need not
        publish one.
-/
def required : Role → List (List Char)
  | .agentProvider => ["issuer".toList, "jwks_uri".toList]
  | .personServer =>
    ["issuer".toList, "jwks_uri".toList, "auth_token_endpoint".toList,
      "person_token_endpoint".toList]
  | .accessServer => ["issuer".toList, "jwks_uri".toList, "auth_token_endpoint".toList]
  | .resource => ["issuer".toList]

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.2.1:
  11.2.1.  Agent Provider Metadata

     Published at /.well-known/aauth-agent.json:

     {
       "issuer": "https://agent.example",
       "jwks_uri": "https://agent.example/.well-known/jwks.json",
       "name": "Example AI Assistant",
       "description": "**Example AI Assistant** drafts and sends email on your behalf.",
       "logo_uri": "https://agent.example/logo.png",
       "logo_dark_uri": "https://agent.example/logo-dark.png",
       "documentation_uri": "https://agent.example/docs",
       "callback_endpoint": "https://agent.example/callback",
       "event_endpoint": "https://agent.example/events",
       "localhost_callback_allowed": true,
       "tos_uri": "https://agent.example/tos",
       "policy_uri": "https://agent.example/privacy"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The agent provider's HTTPS URL (the domain in
        agent identifiers it issues).  Placed in the iss claim of agent
        tokens.
     *  jwks_uri (REQUIRED): URL to the agent provider's JSON Web Key Set.
     *  callback_endpoint (OPTIONAL): The agent's HTTPS callback endpoint
        URL Section 7.3.
     *  event_endpoint (OPTIONAL): HTTPS URL at which the AP receives
        event tokens from resources.  Required if the AP supports AAuth
        Events ([I-D.hardt-aauth-events]).
     *  localhost_callback_allowed (OPTIONAL): Boolean.  Default: false.

draft-hardt-oauth-aauth-protocol-11 11.2.2:
  11.2.2.  Person Server Metadata

     Published at /.well-known/aauth-person.json:

     {
       "issuer": "https://ps.example",
       "name": "Example Person Server",
       "description": "**Example Person Server** — manage which agents act for you and review what they do.",
       "logo_uri": "https://ps.example/logo.png",
       "logo_dark_uri": "https://ps.example/logo-dark.png",
       "documentation_uri": "https://ps.example/docs",
       "tos_uri": "https://ps.example/tos",
       "policy_uri": "https://ps.example/privacy",
       "auth_token_endpoint": "https://ps.example/token",
       "person_token_endpoint": "https://ps.example/person",
       "mission_endpoint": "https://ps.example/mission",
       "permission_endpoint": "https://ps.example/permission",
       "audit_endpoint": "https://ps.example/audit",
       "interaction_endpoint": "https://ps.example/interaction",
       "mission_control_endpoint": "https://ps.example/mission-control",
       "jwks_uri": "https://ps.example/.well-known/jwks.json"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The PS's HTTPS URL.  Placed in the iss claim of
        JWTs issued by the PS.
     *  jwks_uri (REQUIRED): URL to the PS's JSON Web Key Set.
     *  auth_token_endpoint (REQUIRED): URL where agents send token
        requests Section 7.2.
     *  person_token_endpoint (REQUIRED): URL where agents request a
        person token for a resource Section 7.1.
     *  mission_endpoint (OPTIONAL): URL where an agent proposes, updates,
        and completes the missions it owns Section 8.  A mission's own URL
        is {mission_endpoint}/{mission_s256}.
     *  permission_endpoint (OPTIONAL): URL where agents request
        permission for actions not governed by a remote resource
        Section 7.7.
     *  audit_endpoint (OPTIONAL): URL where agents log actions performed
        Section 7.8.
     *  interaction_endpoint (OPTIONAL): URL where agents relay
        interactions to the user through the PS Section 7.6.
     *  mission_control_endpoint (OPTIONAL): URL of the PS's mission
        control plane, where parties other than the owning agent read and
        manage missions Section 8.6.  Its authentication model,
        operations, and responses are out of scope for this document.  A
        PS MAY also use it for a deployment's human-facing administrative
        interface. *Editor's note:* a mission control companion
        specification is TBD.
     *  revocation_endpoint (RECOMMENDED): URL where an agent provider
        revokes an agent token it issued, and where a resource revokes a
        resource token this PS holds Section 11.12.

     *  scopes_supported (RECOMMENDED): Array of scope values the PS
        supports, including identity scopes (e.g., openid, profile, email)
        and enterprise scopes (e.g., tenant, groups, roles).
     *  claims_supported (RECOMMENDED): Array of identity claim names the
        PS can provide (e.g., sub, email, name, tenant).

     The four REQUIRED fields (issuer, jwks_uri, auth_token_endpoint,
     person_token_endpoint) are the whole of what a conformant PS
     publishes.  The OPTIONAL endpoints add missions, permission checks,
     audit, and the relay channel to the person; they do not add
     conformance.

draft-hardt-oauth-aauth-protocol-11 11.2.3:
  11.2.3.  Access Server Metadata

     Published at /.well-known/aauth-access.json:

     {
       "issuer": "https://as.resource.example",
       "name": "Example Access Server",
       "description": "**Example Access Server** — issues access for the Example resource.",
       "logo_uri": "https://as.resource.example/logo.png",
       "logo_dark_uri": "https://as.resource.example/logo-dark.png",
       "documentation_uri": "https://as.resource.example/docs",
       "tos_uri": "https://as.resource.example/tos",
       "policy_uri": "https://as.resource.example/privacy",
       "auth_token_endpoint": "https://as.resource.example/token",
       "jwks_uri": "https://as.resource.example/.well-known/jwks.json"
     }

     Role-specific fields:

     *  issuer (REQUIRED): The AS's HTTPS URL.  Placed in the iss claim of
        auth tokens.
     *  jwks_uri (REQUIRED): URL to the AS's JSON Web Key Set.
     *  auth_token_endpoint (REQUIRED): URL where PSes send token requests
        Section 9.1.
     *  revocation_endpoint (RECOMMENDED): URL where a PS revokes a person
        token it presented to this AS, and where a resource revokes a
        resource token whose aud is this AS Section 11.12.

draft-hardt-oauth-aauth-protocol-11 11.2.4:
  11.2.4.  Resource Metadata

     Published at /.well-known/aauth-resource.json.  A resource MAY
     publish this document, and SHOULD point agents at it from pages they
     reach first Section 11.2.5.  A resource that publishes none can still
     verify identity-based access and issue resource tokens and
     interaction requirements via 401 responses.

     {
       "issuer": "https://resource.example",
       "jwks_uri": "https://resource.example/.well-known/jwks.json",
       "access_mode": "auth-token",
       "name": "Example Data Service",
       "description": "**Example Data Service** stores and serves your documents.",
       "logo_uri": "https://resource.example/logo.png",
       "logo_dark_uri": "https://resource.example/logo-dark.png",
       "documentation_uri": "https://resource.example/docs",
       "tos_uri": "https://resource.example/tos",
       "policy_uri": "https://resource.example/privacy",
       "authorization_endpoint": "https://resource.example/authorize",
       "scope_descriptions": {
         "data.read": "Read access to your data and documents",
         "data.write": "Create and update your data and documents",
         "data.delete": "Permanently delete your data and documents"
       },
       "additional_signature_components": ["content-type", "content-digest"]
     }

     Role-specific fields:

     *  issuer (REQUIRED): The resource's HTTPS URL.  Placed in the iss
        claim of resource tokens.
     *  jwks_uri (REQUIRED when the resource issues resource tokens or
        makes signed calls): URL to the resource's JSON Web Key Set. A
        resource that only verifies agent signatures has no keys to
        publish and MAY omit it.
     *  access_mode (OPTIONAL): The credential flow the resource expects,
        so an agent can plan its first call.  Values defined by this
        document: agent-token (the agent signs with its agent token),
        person-token (the agent signs with a person token), session-token
        (the agent completes the resource's interaction flow and receives
        a session token via AAuth-Access), and auth-token (the agent
        obtains an auth token from its PS using a resource token; the
        initial call MUST present a person token).  Default: agent-token.
        Extensions MAY define further values, recorded in the AAuth Access
        Mode Value Registry Section 15.11; R3 ([I-D.hardt-aauth-r3])
        defines per-call.  An agent that does not recognize a value
        proceeds as with no declaration.  The declaration is advisory: a
        resource MAY return any AAuth-Requirement at runtime Section 11.6
        and MAY apply different modes to different endpoints.  An agent
        MAY use access_mode to skip resources its setup cannot satisfy,
        for example a PS-less agent and auth-token.
     *  authorization_endpoint (OPTIONAL): URL where agents request
        authorization Section 6.6.  When absent, the resource issues
        resource tokens and interaction requirements via 401 responses.

     *  scope_descriptions (OPTIONAL): Object mapping scope values to
        Markdown strings for consent display Section 11.10.
     *  signature_window (OPTIONAL): Integer.  The signature validity
        window in seconds for the created timestamp Section 11.3.4.
        Default: 60.  A resource MAY advertise a larger value for agents
        with poor clock synchronization, or a smaller one.
     *  additional_signature_components (OPTIONAL): Array of HTTP message
        component identifiers ([RFC9421]) that agents MUST include in the
        Signature-Input covered components when signing requests to this
        resource, in addition to the base components Section 11.3.3.1.
     *  revocation_endpoint (RECOMMENDED for a resource that accepts
        person tokens): URL where the issuer of an auth token or person
        token for this resource revokes it Section 11.12.  A resource that
        accepts only agent tokens receives no revocations and need not
        publish one.
-/
def MetadataMembersOk (role : Role) (members : List (List Char)) : Prop :=
  ∀ m ∈ required role, m ∈ members

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
/-- §11.4: "Every key an AAuth server publishes at its jwks_uri MUST carry a
fully-specified alg member"; "A verifier MUST select the key matching kid
without requiring any other member of the JWKS to be usable". -/
structure Jwk where
  kid : Text
  alg : Option Text

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
def PublishedJwksOk (fullySpecified : Text → Prop) (keys : List Jwk) : Prop :=
  ∀ k ∈ keys, ∃ a, k.alg = some a ∧ fullySpecified a

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
def selectKey (kid : Text) (keys : List Jwk) : Option Jwk := keys.find? (·.kid == kid)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
/-- §11.4: "Implementations MUST NOT fetch a given issuer's JWKS more
frequently than once per minute." Fetch times for one issuer, in order. -/
def FetchRateOk : List Nat → Prop
  | [] | [_] => True
  | a :: b :: rest => a + 60 ≤ b ∧ FetchRateOk (b :: rest)

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.4:
  11.4.  JWKS Discovery and Caching

     All AAuth token verification requires discovering the issuer's
     signing keys via the {iss}/.well-known/{dwk} pattern defined in the
     HTTP Signature Keys specification
     ([I-D.hardt-httpbis-signature-key]).

     Every key an AAuth server publishes at its jwks_uri MUST carry a
     fully-specified alg member Section 11.3.1, even though [RFC7517]
     makes the member OPTIONAL; the Signature-Key header identifies a key
     without describing it, so the JWKS is the only channel for the
     algorithm.  Deployments reusing an existing JWKS need only ensure
     that the keys AAuth selects by kid carry alg.

     A verifier MUST select the key matching kid without requiring any
     other member of the JWKS to be usable, and MUST NOT fail because an
     unselected member names a key type or algorithm it does not
     implement.

     Implementations MUST cache JWKS responses and SHOULD respect HTTP
     cache headers (Cache-Control, Expires).  On an unknown kid in a JWT
     header, an implementation SHOULD refresh the cached JWKS for that
     issuer.  Implementations MUST NOT fetch a given issuer's JWKS more
     frequently than once per minute.  If a JWKS fetch fails,
     implementations SHOULD use the cached JWKS if available and SHOULD
     retry with exponential backoff.  Cached JWKS entries SHOULD be
     discarded after a maximum of 24 hours regardless of cache headers.

     If a cached key matching the JWT kid fails signature verification,
     the verifier SHOULD refresh the issuer's JWKS once and retry before
     returning unknown_key (if the key is then absent) or invalid_jwt (if
     verification still fails), subject to the once-per-minute floor.

     Before fetching any issuer metadata or jwks_uri, verifiers MUST apply
     egress admission per ([I-D.hardt-httpbis-signature-key]).
-/
/-- §11.4: "Cached JWKS entries SHOULD be discarded after a maximum of 24
hours regardless of cache headers." -/
def CacheAgeRecommended (fetchedAt now : Nat) : Prop := now ≤ fetchedAt + 86400

end AAuth.Branches
